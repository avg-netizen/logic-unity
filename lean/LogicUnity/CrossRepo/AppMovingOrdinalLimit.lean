import LogicUnity.CrossRepo.AppMovingOrdinalLaverSteel

/-! Realization in one limit structure (the ω-th iterate) plus Laver–Steel.

Here no equivariance is asked of an ordinal invariant. Instead, every
stage maps into one limit left-distributive structure `L` (in the `I3`
reading: the elementary embeddings of the direct limit `N` of `V_λ` along
`t_n`). The maps `ι n` are homomorphisms, and the promotion is absorbed:
`ι (n+1) (t_n · a) = ι n a`. The cap levels have limit images `Γ n k`,
absorbed in the same way. Equal reverse depth means congruence modulo the
limit cap, and every realized capped word is active there. The one
substantive requirement is the Laver–Steel property at each limit cap:
there is no infinite chain `x, x·c₀, (x·c₀)·c₁, …` (up to congruence) of
words active below the cap. Then `SameCapLess` is well-founded, with an
explicit `Ordinal` chart (the Laver–Steel rank at the limit cap). -/
namespace LogicUnity.CrossRepo.AppMovingOrdinalLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingRawLift AppFirstMovingCap AppMovingCapFrontier AppMovingCapDichotomy
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingObserver
open AppMovingObserverBarrier AppMovingOrdinalTransfer AppMovingOrdinalLaverSteel AppRibbonCopy

universe u

variable {H : Leveled}

/-- One limit structure realizing every stage, with Laver–Steel at each
limit cap. -/
structure LimitLaverSteel (H : Leveled) where
  /-- Limit embeddings. -/
  L : Type u
  app : L → L → L
  /-- Limit cap labels (images of the critical levels). -/
  Cap : Type u
  Γ : ℕ → ℕ → Cap
  Γ_next : ∀ n k, Γ (n+1) ((canonicalAlgebra H).act
    (transition (canonicalAlgebra H) generator n) k) = Γ n k
  ι : ℕ → (canonicalAlgebra H).A → L
  ι_app : ∀ n a b, ι n ((canonicalAlgebra H).app a b) = app (ι n a) (ι n b)
  ι_next : ∀ n a, ι (n+1) ((canonicalAlgebra H).app
    (transition (canonicalAlgebra H) generator n) a) = ι n a
  /-- Congruence modulo a limit cap. -/
  Same : Cap → L → L → Prop
  same_equiv : ∀ γ, Equivalence (Same γ)
  same_right : ∀ γ x y c, Same γ x y → Same γ (app x c) (app y c)
  /-- Equal Laver value at the cap means congruence at the limit cap. -/
  same_of_eval : ∀ n (C D : Capped (canonicalAlgebra H)), C.top = D.top →
    evalL C.top (read C.word) = evalL D.top (read D.word) →
    Same (Γ n C.top) (ι n C.word) (ι n D.word)
  Active : Cap → L → Prop
  active_ι : ∀ n (C : Capped (canonicalAlgebra H)), Active (Γ n C.top) (ι n C.word)
  /-- Laver–Steel at each limit cap. -/
  laverSteel : ∀ γ, WellFounded (fun y x => Active γ y ∧ ∃ c, Same γ y (app x c))

namespace LimitLaverSteel

variable (R : LimitLaverSteel.{u} H)

/-- The chain relation at a limit cap: `y` is an active right multiple of `x`. -/
def Chain (γ : R.Cap) (y x : R.L) : Prop := R.Active γ y ∧ ∃ c, R.Same γ y (R.app x c)

noncomputable def rank (γ : R.Cap) (x : R.L) : Ordinal.{u} :=
  @IsWellFounded.rank _ (R.Chain γ) ⟨R.laverSteel γ⟩ x

theorem rank_lt {γ : R.Cap} {x y : R.L} (h : R.Chain γ y x) : R.rank γ y < R.rank γ x :=
  @IsWellFounded.rank_lt_of_rel _ _ _ _ ⟨R.laverSteel γ⟩ h

theorem rank_le {γ : R.Cap} {x : R.L} {o : Ordinal.{u}}
    (h : ∀ y, R.Chain γ y x → R.rank γ y < o) : R.rank γ x ≤ o := by
  unfold rank
  rw [@IsWellFounded.rank_eq _ (R.Chain γ) ⟨R.laverSteel γ⟩]
  exact Ordinal.iSup_le (fun b => Order.succ_le_of_lt (h b.val b.prop))

theorem chain_congr {γ : R.Cap} {x x' y : R.L} (s : R.Same γ x x') (h : R.Chain γ y x) :
    R.Chain γ y x' := by
  obtain ⟨act,c,e⟩ := h
  exact ⟨act,c,(R.same_equiv γ).trans e (R.same_right γ x x' c s)⟩

/-- The Laver–Steel rank depends only on the class at the cap. -/
theorem rank_congr {γ : R.Cap} {x x' : R.L} (s : R.Same γ x x') :
    R.rank γ x = R.rank γ x' :=
  le_antisymm (R.rank_le (fun _ h => R.rank_lt (R.chain_congr s h)))
    (R.rank_le (fun _ h => R.rank_lt (R.chain_congr ((R.same_equiv γ).symm s) h)))

/-- The chart of a state: its Laver–Steel rank at its limit cap. -/
noncomputable def chart (S : State H) : Ordinal.{u} :=
  R.rank (R.Γ S.stage S.localCap.top) (R.ι S.stage S.localCap.word)

theorem chart_next (S : State H) : R.chart S.next = R.chart S := by
  unfold chart
  change R.rank (R.Γ (S.stage+1) ((canonicalAlgebra H).act
      (transition (canonicalAlgebra H) generator S.stage) S.localCap.top))
    (R.ι (S.stage+1) ((canonicalAlgebra H).app
      (transition (canonicalAlgebra H) generator S.stage) S.localCap.word)) = _
  rw [R.Γ_next,R.ι_next]

theorem chart_future (S : State H) (d : ℕ) : R.chart (S.future d) = R.chart S := by
  induction d with
  | zero => rfl
  | succ d ih => exact (R.chart_next (S.future d)).trans ih

/-- Every active right multiplication strictly lowers the chart. -/
theorem chart_step (S : State H) (c : (canonicalAlgebra H).A) (act) :
    R.chart (rmul S c act) < R.chart S := by
  apply R.rank_lt
  refine ⟨R.active_ι S.stage (rmul S c act).localCap,R.ι S.stage c,?_⟩
  change R.Same _ (R.ι S.stage ((canonicalAlgebra H).app S.localCap.word c)) _
  rw [R.ι_app]
  exact (R.same_equiv _).refl _

theorem chart_congr {X Y : State H} (st : X.stage = Y.stage)
    (top : X.localCap.top = Y.localCap.top) (dep : depth X.localCap = depth Y.localCap) :
    R.chart X = R.chart Y := by
  have ev : evalL X.localCap.top (read X.localCap.word) =
      evalL Y.localCap.top (read Y.localCap.word) := by
    have a := evalL_range X.localCap.top (read X.localCap.word)
    have b := evalL_range Y.localCap.top (read Y.localCap.word)
    unfold depth at dep
    rw [top] at a dep ⊢
    omega
  unfold chart
  rw [st]
  have s := R.same_of_eval Y.stage X.localCap Y.localCap top ev
  rw [R.rank_congr s,top]

/-- The limit chart is an ordinal Laver–Steel realization, with trivial
stage maps and direct limit. -/
noncomputable def toLaverSteel : LaverSteelRealization H Ordinal.{u} Ordinal.{u} where
  T _ := id
  ρ := R.chart
  ρ_next := R.chart_next
  ρ_cong _ _ := R.chart_congr
  ρ_step := R.chart_step
  π _ := id
  π_mono _ := strictMono_id
  π_glue _ _ := rfl

/-- **Transfer from the limit.** -/
theorem wf (R : LimitLaverSteel.{u} H) : WellFounded (SameCapLess (H:=H)) :=
  R.toLaverSteel.toRealization.wf

theorem block (R : LimitLaverSteel.{u} H) : SameCapBlock H := R.toLaverSteel.block

end LimitLaverSteel

/-- Total Laver F plus a limit realization with Laver–Steel gives rank
existence for every valid pattern. -/
theorem general_rank_of_F_and_limit (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (R : LimitLaverSteel.{u} (leveled_of_F h)) :
    ∀ P, RawBLPWellFormed.Valid P → RawMacroLeaves.Ranked P :=
  general_rank_of_F_and_laverSteel h R.toLaverSteel

#print axioms LimitLaverSteel.rank_congr
#print axioms LimitLaverSteel.chart_next
#print axioms LimitLaverSteel.wf
#print axioms general_rank_of_F_and_limit

end LogicUnity.CrossRepo.AppMovingOrdinalLimit
