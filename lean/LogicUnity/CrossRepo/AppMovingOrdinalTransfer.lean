import LogicUnity.CrossRepo.AppMovingSameCapSubsumes
import Mathlib.SetTheory.Ordinal.Rank

/-! Transfer from an ordinal realization of the moving depth data.

A realization supplies, for every state, a point `ρ S` of a preorder `β`
(the "ordinals of `V_λ`"). The promotion `S ↦ S.next`, which is genuine
application of the stage's translating word, acts on `β` by a map `T n`
(the action of `t_n` on ordinals). Same-stage, same-cap depth comparisons
are read strictly monotonically, and there is a direct limit `Ω` that is
well-founded (the ordinals of the ω-th iterate). Then `SameCapLess` is
well-founded, so `SameCapBlock` holds and, under total Laver F, every
valid pattern is ranked.

The hypothesis is exact: `SameCapBlock H` holds iff such a realization
exists, already with `β = Ω = Ordinal` and identity maps. So the
structure neither weakens nor strengthens the open block. Its content is
in how a realization is *supplied*; see `AppMovingOrdinalLaverSteel`. -/
namespace LogicUnity.CrossRepo.AppMovingOrdinalTransfer

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingRawLift AppFirstMovingCap AppMovingCapFrontier AppMovingCapDichotomy
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppHigherMovingShoulder AppRibbonCopy

universe u v

variable {H : Leveled}

/-- An ordinal-valued realization of the moving depth data.

* `T n` is the action on `β` of the stage-`n` translating word;
* `ρ` is induced by application: `ρ S.next = T S.stage (ρ S)`;
* `ρ` reads same-stage, same-cap reverse depths strictly monotonically;
* `π n : β → Ω` are the direct-limit maps into a well-founded `Ω`,
  strictly monotone and coherent with `T`. -/
structure OrdinalDepthRealization (H : Leveled) (β : Type u) (Ω : Type v)
    [Preorder β] [Preorder Ω] [WellFoundedLT Ω] where
  T : ℕ → β → β
  ρ : State H → β
  ρ_next : ∀ S, ρ S.next = T S.stage (ρ S)
  ρ_local : ∀ X Y : State H, X.stage = Y.stage → X.localCap.top = Y.localCap.top →
    depth X.localCap < depth Y.localCap → ρ X < ρ Y
  π : ℕ → β → Ω
  π_mono : ∀ n, StrictMono (π n)
  π_glue : ∀ n x, π (n+1) (T n x) = π n x

section Transfer

variable {β : Type u} {Ω : Type v} [Preorder β] [Preorder Ω] [WellFoundedLT Ω]

/-- The chart read off a realization: limit image of the realized point. -/
def OrdinalDepthRealization.chart (R : OrdinalDepthRealization H β Ω) (S : State H) : Ω :=
  R.π S.stage (R.ρ S)

theorem OrdinalDepthRealization.chart_next (R : OrdinalDepthRealization H β Ω) (S : State H) :
    R.chart S.next = R.chart S := by
  unfold chart
  rw [R.ρ_next]
  exact R.π_glue _ _

theorem OrdinalDepthRealization.chart_future (R : OrdinalDepthRealization H β Ω)
    (S : State H) (d : ℕ) : R.chart (S.future d) = R.chart S := by
  induction d with
  | zero => rfl
  | succ d ih => exact (R.chart_next (S.future d)).trans ih

/-- **Transfer.** A realization makes every same-cap descent a strict
descent in `Ω`. -/
theorem OrdinalDepthRealization.chart_lt (R : OrdinalDepthRealization H β Ω)
    {X Y : State H} (go : SameCapLess X Y) : R.chart X < R.chart Y := by
  obtain ⟨d,st,top,lt⟩ := go
  rw [←R.chart_future Y d]
  unfold OrdinalDepthRealization.chart
  rw [st]
  exact R.π_mono _ (R.ρ_local X (Y.future d) st top lt)

theorem OrdinalDepthRealization.wf (R : OrdinalDepthRealization H β Ω) :
    WellFounded (SameCapLess (H:=H)) :=
  (InvImage.wf R.chart wellFounded_lt).mono (fun _ _ go => R.chart_lt go)

theorem OrdinalDepthRealization.block (R : OrdinalDepthRealization H β Ω) :
    SameCapBlock H := by
  intro r
  apply (sameCap_wf_iff H r).mp
  exact InvImage.wf (fun X : {S : State H // Under r S} => X.val) R.wf

/-- Total Laver F plus an ordinal realization gives rank existence. -/
theorem general_rank_of_F_and_realization (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (R : OrdinalDepthRealization (leveled_of_F h) β Ω) :
    ∀ P, RawBLPWellFormed.Valid P → RawMacroLeaves.Ranked P :=
  general_rank_of_F_and_block h R.block

end Transfer

/-! ### Exactness: the realization is equivalent to `SameCapBlock`. -/

theorem future_succ (S : State H) (d : ℕ) : S.future (d+1) = S.next.future d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (S.future (d+1)).next = (S.next.future d).next
    rw [ih]

theorem sameCap_of_next {Z S : State H} (go : SameCapLess Z S.next) : SameCapLess Z S := by
  obtain ⟨d,st,top,lt⟩ := go
  exact ⟨d+1,by rw [future_succ]; exact st,by rw [future_succ]; exact top,
    by rw [future_succ]; exact lt⟩

theorem next_sameCap_next {Z S : State H} (st : Z.stage = S.stage)
    (top : Z.localCap.top = S.localCap.top) (lt : depth Z.localCap < depth S.localCap) :
    SameCapLess Z.next S.next := by
  refine ⟨0,?_,?_,?_⟩
  · change Z.stage+1 = S.stage+1
    rw [st]
  · change Z.next.localCap.top = S.next.localCap.top
    rw [top_next,top_next,st,top]
  · change depth Z.next.localCap < depth S.next.localCap
    rw [depth_next,depth_next,st,top]
    exact depthMap_lt lt (depth_lt_pow _)

theorem sameCap_next_of_succ {Z S : State H} {d : ℕ}
    (st : Z.stage = (S.future (d+1)).stage)
    (top : Z.localCap.top = (S.future (d+1)).localCap.top)
    (lt : depth Z.localCap < depth (S.future (d+1)).localCap) :
    SameCapLess Z S.next := by
  rw [future_succ] at st top lt
  exact ⟨d,st,top,lt⟩

section Rank

variable (wf : WellFounded (SameCapLess (H:=H)))

private noncomputable def rk (S : State H) : Ordinal.{0} :=
  @IsWellFounded.rank _ (SameCapLess (H:=H)) ⟨wf⟩ S

private theorem rk_lt {X Y : State H} (go : SameCapLess X Y) : rk wf X < rk wf Y :=
  @IsWellFounded.rank_lt_of_rel _ _ _ _ ⟨wf⟩ go

private theorem rk_le {S : State H} {o : Ordinal.{0}}
    (h : ∀ Z, SameCapLess Z S → rk wf Z < o) : rk wf S ≤ o := by
  unfold rk
  rw [@IsWellFounded.rank_eq _ _ ⟨wf⟩]
  exact Ordinal.iSup_le (fun b => Order.succ_le_of_lt (h b.val b.prop))

/-- The rank is invariant under promotion. -/
theorem rk_next (S : State H) : rk wf S.next = rk wf S := by
  induction S using wf.induction with
  | _ S ih =>
    apply le_antisymm
    · exact rk_le wf (fun Z go => rk_lt wf (sameCap_of_next go))
    · apply rk_le wf
      intro Z go
      obtain ⟨d,st,top,lt⟩ := go
      cases d with
      | zero =>
        rw [←ih Z ⟨0,st,top,lt⟩]
        exact rk_lt wf (next_sameCap_next st top lt)
      | succ d => exact rk_lt wf (sameCap_next_of_succ st top lt)

/-- From global well-foundedness, the trivial ordinal realization. -/
noncomputable def realization_of_wf : OrdinalDepthRealization H Ordinal.{0} Ordinal.{0} where
  T _ := id
  ρ := rk wf
  ρ_next S := rk_next wf S
  ρ_local _ _ st top lt := rk_lt wf ⟨0,st,top,lt⟩
  π _ := id
  π_mono _ := strictMono_id
  π_glue _ _ := rfl

end Rank

/-- Every state lies under some rail. -/
theorem under_some (S : State H) : ∃ r, Under r S := by
  refine ⟨S.localCap.top,?_⟩
  unfold Under railCap
  have := (kappa_strictMono (canonicalAlgebra H) generator).le_apply
    (x := S.stage+2+S.localCap.top)
  omega

theorem under_of_sameCap {r : ℕ} {X Y : State H} (u : Under r Y) (go : SameCapLess X Y) :
    Under r X := by
  obtain ⟨d,st,top,_⟩ := go
  unfold Under
  rw [st,top]
  exact under_future u d

/-- The rail-wise numeric block gives global well-foundedness. -/
theorem wf_of_block (block : SameCapBlock H) : WellFounded (SameCapLess (H:=H)) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨r,u⟩ := under_some S
  have wfr := (sameCap_wf_iff H r).mpr (block r)
  have key : ∀ X : {S : State H // Under r S}, Acc SameCapLess X.val := by
    intro X
    induction X using wfr.induction with
    | _ X ih =>
      constructor
      intro Z go
      exact ih ⟨Z,under_of_sameCap X.prop go⟩ go
  exact key ⟨S,u⟩

/-- **Exactness.** The open block holds iff an ordinal realization exists. -/
theorem block_iff_realization :
    SameCapBlock H ↔ Nonempty (OrdinalDepthRealization H Ordinal.{0} Ordinal.{0}) :=
  ⟨fun b => ⟨realization_of_wf (wf_of_block b)⟩, fun ⟨R⟩ => R.block⟩

#print axioms OrdinalDepthRealization.chart_lt
#print axioms OrdinalDepthRealization.block
#print axioms general_rank_of_F_and_realization
#print axioms rk_next
#print axioms wf_of_block
#print axioms block_iff_realization

end LogicUnity.CrossRepo.AppMovingOrdinalTransfer
