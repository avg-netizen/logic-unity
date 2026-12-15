import LogicUnity.CrossRepo.AppMovingRankDom
import LogicUnity.CrossRepo.AppMovingOrdinalTransfer

/-! **L2, chart form.** An ordinal depth realization (A-R1072; equivalent
to `SameCapBlock`, A-R1068) has height at least every Candidate A rank.

`Below` is not read by the chart directly: a `Below` step is either a
transported-cap descent `CapLT` or a same-cap descent `SameCapLess`
(`below_cap_or_observer`), and the chart reads only the second. The
first is read one rail higher through the dyadic copy
(`capLT_to_sameCap`). On a rail the lexicographic ordinal

  `B * capRank X + sameRank X`,  `B = ⨆ succ sameRank` on the rail,

strictly decreases along `Below` (the cap rank is monotone along
`CapLE`, which every `Below` step satisfies). L2 then bounds every rank
by it, and both coordinates are bounded by chart values:

  `α ≤ h_r * χ (copy S) + χ S < h_r * h_(r+1)`,

with `χ` the chart, `h_r = ⨆ succ χ` over rail `r`, and `r = P.length-1`
the rail of the stage-0 root. -/
namespace LogicUnity.CrossRepo.AppMovingRankDomChart

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open AppDyadicCritical AppMovingRawLift RawCallOrder RawBLPWellFormed AppMovingRankDom
open AppMovingCapFrontier AppMovingCapDichotomy AppMovingSameCapSubsumes AppMovingOrdinalTransfer

universe u

variable {H : Leveled}

/-! ### L2 restricted to a rail. -/

/-- L2 for a chart that is only known to be strict along `Below` below
rail-`r` states. -/
theorem rank_le_rail_chart (r : ℕ) (c : State H → Ordinal.{0})
    (mono : ∀ X Y, Under r Y → Below X Y → c X < c Y)
    {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α) :
    ∀ S : State H, Under r S → Realized S P → α ≤ c S := by
  induction h with
  | zero _ => exact fun _ _ _ => zero_le
  | @del p a hc _ ih =>
    intro S u R
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R (Q:=p.dropLast) (j:=0) (by simp [rawStep,hc])
    exact (ih X (under_below u go) R').trans (mono X S u go).le
  | @succ p a hc _ ih =>
    intro S u R
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R (Q:=p.dropLast) (j:=0) (by simp [rawStep,hc])
    exact Order.add_one_le_of_lt ((ih X (under_below u go) R').trans_lt (mono X S u go))
  | @lim p f q hc hq _ ih =>
    intro S u R
    refine Ordinal.iSup_le (fun m => ?_)
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R (Q:=q m) (j:=m) (by simpa [rawStep,hc] using hq m)
    exact ((ih m X (under_below u go) R').trans_lt (mono X S u go)).le
  | @trans p q a hc hm _ ih =>
    intro S u R
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R (Q:=q) (j:=0) (by simp [rawStep,hc,hm])
    exact (ih X (under_below u go) R').trans (mono X S u go).le

/-! ### Ranks of relations on a rail. -/

abbrev Rail (H : Leveled) (r : ℕ) := {S : State H // Under r S}

def railRel (rel : State H → State H → Prop) (r : ℕ) (X Y : Rail H r) : Prop := rel X.val Y.val

open Classical in
/-- Rank on the rail, extended by `0` off the rail. -/
noncomputable def railRank (rel : State H → State H → Prop) (r : ℕ)
    (wf : WellFounded (railRel rel r)) (S : State H) : Ordinal.{0} :=
  if u : Under r S then @IsWellFounded.rank _ (railRel rel r) ⟨wf⟩ ⟨S,u⟩ else 0

section RailRank

variable {rel : State H → State H → Prop} {r : ℕ} (wf : WellFounded (railRel rel r))

theorem railRank_on {S : State H} (u : Under r S) :
    railRank rel r wf S = @IsWellFounded.rank _ (railRel rel r) ⟨wf⟩ ⟨S,u⟩ := by
  unfold railRank
  rw [dif_pos u]

theorem railRank_lt {X Y : State H} (ux : Under r X) (uy : Under r Y) (go : rel X Y) :
    railRank rel r wf X < railRank rel r wf Y := by
  rw [railRank_on wf ux,railRank_on wf uy]
  exact @IsWellFounded.rank_lt_of_rel _ _ _ _ ⟨wf⟩ (show railRel rel r ⟨X,ux⟩ ⟨Y,uy⟩ from go)

/-- The rank is monotone along any inclusion of lower sets. -/
theorem railRank_le_of_sub {X Y : State H} (ux : Under r X) (uy : Under r Y)
    (sub : ∀ Z, Under r Z → rel Z X → rel Z Y) :
    railRank rel r wf X ≤ railRank rel r wf Y := by
  rw [railRank_on wf ux,@IsWellFounded.rank_eq _ _ ⟨wf⟩]
  refine Ordinal.iSup_le (fun b => Order.succ_le_of_lt ?_)
  rw [←railRank_on wf b.val.prop]
  exact railRank_lt wf b.val.prop uy (sub _ b.val.prop b.prop)

/-- The rank is below any ordinal map strictly monotone on the rail. -/
theorem railRank_le_of_strictMono (χ : State H → Ordinal.{0})
    (mono : ∀ X Y, Under r X → Under r Y → rel X Y → χ X < χ Y)
    {S : State H} (u : Under r S) : railRank rel r wf S ≤ χ S := by
  have key : ∀ Z : Rail H r, railRank rel r wf Z.val ≤ χ Z.val := by
    intro Z
    induction Z using wf.induction with
    | _ Z ih =>
      rw [railRank_on wf Z.prop,@IsWellFounded.rank_eq _ _ ⟨wf⟩]
      refine Ordinal.iSup_le (fun b => Order.succ_le_of_lt ?_)
      rw [←railRank_on wf b.val.prop]
      exact (ih b.val b.prop).trans_lt (mono _ _ b.val.prop Z.prop b.prop)
  exact key ⟨S,u⟩

end RailRank

/-! ### The lexicographic moving chart on a rail. -/

section Lex

variable (r : ℕ) (wcap : WellFounded (railRel (CapLT (H:=H)) r))
  (wsame : WellFounded (railRel (SameCapLess (H:=H)) r))

/-- The bound on same-cap ranks over the rail. -/
noncomputable def sameBound : Ordinal.{0} :=
  ⨆ X : Rail H r, Order.succ (railRank SameCapLess r wsame X.val)

theorem same_lt_bound {S : State H} (u : Under r S) :
    railRank SameCapLess r wsame S < sameBound r wsame :=
  (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun X : Rail H r =>
    Order.succ (railRank SameCapLess r wsame X.val)) ⟨S,u⟩)

/-- The lexicographic chart. -/
noncomputable def lexChart (S : State H) : Ordinal.{0} :=
  sameBound r wsame * railRank CapLT r wcap S + railRank SameCapLess r wsame S

theorem lexChart_lt {X Y : State H} (uy : Under r Y) (go : Below X Y) :
    lexChart r wcap wsame X < lexChart r wcap wsame Y := by
  have ux := under_below uy go
  unfold lexChart
  set B := sameBound r wsame
  rcases below_cap_or_observer go with c|s
  · have a := railRank_lt wcap ux uy c
    calc B * railRank CapLT r wcap X + railRank SameCapLess r wsame X
        < B * railRank CapLT r wcap X + B := (add_lt_add_iff_left _).2 (same_lt_bound r wsame ux)
      _ = B * Order.succ (railRank CapLT r wcap X) := (Ordinal.mul_succ _ _).symm
      _ ≤ B * railRank CapLT r wcap Y := mul_le_mul' le_rfl (Order.succ_le_of_lt a)
      _ ≤ _ := le_self_add
  · have a : railRank CapLT r wcap X ≤ railRank CapLT r wcap Y :=
      railRank_le_of_sub wcap ux uy (fun Z _ z => capLT_capLE z (below_capLE go))
    calc B * railRank CapLT r wcap X + railRank SameCapLess r wsame X
        < B * railRank CapLT r wcap X + railRank SameCapLess r wsame Y :=
          (add_lt_add_iff_left _).2 (railRank_lt wsame ux uy s)
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl a) le_rfl

/-- **L2 with a lexicographic moving chart**: on a rail where both halves
of the obstruction dichotomy are well-founded, every realized rank is
bounded by `B * capRank + sameRank`. -/
theorem rank_le_lexChart {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α)
    {S : State H} (u : Under r S) (R : Realized S P) : α ≤ lexChart r wcap wsame S :=
  rank_le_rail_chart r (lexChart r wcap wsame) (fun _ _ uy go => lexChart_lt r wcap wsame uy go)
    h S u R

end Lex

/-! ### Reading the lexicographic chart off an ordinal depth realization. -/

section Realization

variable {β : Type u} [Preorder β] (R : OrdinalDepthRealization H β Ordinal.{0})
include R

theorem wsame_of (r : ℕ) : WellFounded (railRel (SameCapLess (H:=H)) r) :=
  InvImage.wf (fun X : Rail H r => X.val) R.wf

theorem wcap_of (r : ℕ) : WellFounded (railRel (CapLT (H:=H)) r) :=
  capLT_wf_of_sameCap r (wsame_of R (r+1))

/-- The height of the chart on rail `r`. -/
noncomputable def height (r : ℕ) : Ordinal.{0} :=
  ⨆ X : Rail H r, Order.succ (R.chart X.val)

theorem chart_lt_height {r : ℕ} {S : State H} (u : Under r S) : R.chart S < height R r :=
  (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun X : Rail H r => Order.succ (R.chart X.val)) ⟨S,u⟩)

theorem sameRank_le_chart {r : ℕ} {S : State H} (u : Under r S) :
    railRank SameCapLess r (wsame_of R r) S ≤ R.chart S :=
  railRank_le_of_strictMono _ R.chart (fun _ _ _ _ go => R.chart_lt go) u

/-- The transported-cap rank is read by the chart one rail higher. -/
theorem capRank_le_chart {r : ℕ} {S : State H} (u : Under r S) :
    railRank CapLT r (wcap_of R r) S ≤ R.chart (dyadicCopy r ⟨S,u⟩).val := by
  classical
  let χ : State H → Ordinal.{0} := fun X => if v : Under r X then R.chart (dyadicCopy r ⟨X,v⟩).val else 0
  have e : χ S = R.chart (dyadicCopy r ⟨S,u⟩).val := by simp only [χ,dif_pos u]
  rw [←e]
  refine railRank_le_of_strictMono _ χ (fun X Y ux uy go => ?_) u
  simp only [χ,dif_pos ux,dif_pos uy]
  exact R.chart_lt (capLT_to_sameCap (X:=⟨X,ux⟩) (Y:=⟨Y,uy⟩) go)

theorem sameBound_le_height (r : ℕ) : sameBound r (wsame_of R r) ≤ height R r :=
  Ordinal.iSup_le (fun X => (Order.succ_le_succ (sameRank_le_chart R X.prop)).trans
    (Ordinal.le_iSup (fun X : Rail H r => Order.succ (R.chart X.val)) X))

/-- **Chart form of L2.** Every Candidate A rank of a pattern realized
on rail `r` is bounded by the chart: `α ≤ h_r * χ(copy S) + χ S`. -/
theorem rank_le_chart_expr {r : ℕ} {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α)
    {S : State H} (u : Under r S) (Rz : Realized S P) :
    α ≤ height R r * R.chart (dyadicCopy r ⟨S,u⟩).val + R.chart S := by
  refine (rank_le_lexChart r (wcap_of R r) (wsame_of R r) h u Rz).trans ?_
  unfold lexChart
  exact add_le_add (mul_le_mul' (sameBound_le_height R r) (capRank_le_chart R u))
    (sameRank_le_chart R u)

/-- Hence `α < h_r * h_(r+1)`. -/
theorem rank_lt_height_mul {r : ℕ} {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α)
    {S : State H} (u : Under r S) (Rz : Realized S P) :
    α < height R r * height R (r+1) := by
  refine (rank_le_chart_expr R h u Rz).trans_lt ?_
  calc height R r * R.chart (dyadicCopy r ⟨S,u⟩).val + R.chart S
      < height R r * R.chart (dyadicCopy r ⟨S,u⟩).val + height R r :=
        (add_lt_add_iff_left _).2 (chart_lt_height R u)
    _ = height R r * Order.succ (R.chart (dyadicCopy r ⟨S,u⟩).val) := (Ordinal.mul_succ _ _).symm
    _ ≤ height R r * height R (r+1) :=
        mul_le_mul' le_rfl (Order.succ_le_of_lt (chart_lt_height R (dyadicCopy r ⟨S,u⟩).prop))

/-- **Any ordinal depth chart has height ≥ every Candidate A rank**: for
a valid `P` of rank `α`, with `r = P.length-1` the rail of its root,
`α < h_r * h_(r+1)`. -/
theorem valid_rank_lt_height {P : Pat} (v : Valid P) {α : Ordinal.{0}} (h : HasRankRaw P α) :
    α < height R (P.length-1) * height R (P.length-1+1) := by
  obtain ⟨S,u,⟨Rz⟩⟩ := root_rail H v
  exact rank_lt_height_mul R h u Rz

end Realization

/-- The same in terms of the numeric open block: `SameCapBlock` supplies a
realization whose chart heights dominate every Candidate A rank. -/
theorem block_rank_lt_height (block : SameCapBlock H) :
    ∃ R : OrdinalDepthRealization H Ordinal.{0} Ordinal.{0},
      ∀ P, Valid P → ∀ α, HasRankRaw P α → α < height R (P.length-1) * height R (P.length-1+1) := by
  obtain ⟨R⟩ := (block_iff_realization (H:=H)).mp block
  exact ⟨R,fun _ v _ h => valid_rank_lt_height R v h⟩

/-- Instance: under any ordinal realization, `ε₀ < h_5 * h_6` (the root
rail of `p_ep`, length 6). -/
theorem epsilon0_lt_height {β : Type u} [Preorder β] (R : OrdinalDepthRealization H β Ordinal.{0}) :
    veblen 1 0 < height R 5 * height R 6 :=
  valid_rank_lt_height R pEp_valid raw_rank_pEp

#print axioms rank_le_rail_chart
#print axioms rank_le_lexChart
#print axioms rank_le_chart_expr
#print axioms valid_rank_lt_height
#print axioms block_rank_lt_height
#print axioms epsilon0_lt_height

end LogicUnity.CrossRepo.AppMovingRankDomChart
