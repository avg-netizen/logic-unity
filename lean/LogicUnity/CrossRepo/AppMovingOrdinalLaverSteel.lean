import LogicUnity.CrossRepo.AppMovingOrdinalTransfer

/-! The Laver–Steel form of an ordinal depth realization.

At a fixed stage and cap, a smaller reverse depth is reached from a larger
one by right multiplication by the generator, staying active below the cap
(`value p ⋆ 1 = p+1` in the Laver table). So it suffices that the realized
point *strictly drops along active right multiplication* and depends only
on the class of the word at the cap. That is the shape of the rank of an
embedding in the tree of active right-multiplication chains below a fixed
critical point, whose well-foundedness is the Laver–Steel theorem in an
`I3` algebra. Equivariance under the stage maps and a well-founded direct
limit are still required, unchanged from `OrdinalDepthRealization`. -/
namespace LogicUnity.CrossRepo.AppMovingOrdinalLaverSteel

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingRawLift AppFirstMovingCap AppMovingCapFrontier AppMovingCapDichotomy
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingObserver
open AppMovingOrdinalTransfer Proofs.III25

universe u v

variable {H : Leveled}

/-- Right multiplication of a state's word, at the same stage and cap. -/
noncomputable def rmul (S : State H) (c : (canonicalAlgebra H).A)
    (act : (canonicalAlgebra H).crit ((canonicalAlgebra H).app S.localCap.word c)
      < S.localCap.top) : State H :=
  ⟨S.stage,⟨S.localCap.top,(canonicalAlgebra H).app S.localCap.word c,act⟩⟩

/-- Right multiplication by the generator lowers the reverse depth by one,
and stays active, whenever the depth is at least two. -/
theorem gen_step (S : State H) (two : 2 ≤ depth S.localCap) :
    ∃ act, depth (rmul S generator act).localCap+1 = depth S.localCap := by
  let k := S.localCap.top
  let a := evalL k (read S.localCap.word)
  have ar := evalL_range k (read S.localCap.word)
  have da : depth S.localCap = 2^k-a := rfl
  have small : a+1 < 2^k := by omega
  have gen1 : evalL k (read generator) = 1 := read_mk LTerm.gen k
  have val : evalL k (read ((canonicalAlgebra H).app S.localCap.word generator)) = a+1 := by
    rw [canonical_eval_app]
    change value (2^k) a (evalL k (read generator)) = a+1
    rw [gen1]
    exact (value_source (2^k)).first ar.1 (by omega)
  have act : (canonicalAlgebra H).crit ((canonicalAlgebra H).app S.localCap.word generator)
      < S.localCap.top := by
    rw [canonical_critical_read]
    by_contra! hi
    have e := (sig_zero H _ _).mpr hi
    change evalL k _ = 2^k at e
    omega
  refine ⟨act,?_⟩
  change 2^k-evalL k (read ((canonicalAlgebra H).app S.localCap.word generator))+1 = depth S.localCap
  rw [val,da]
  omega

/-- A realization whose points strictly drop along active right
multiplication and depend only on the class at the cap. -/
structure LaverSteelRealization (H : Leveled) (β : Type u) (Ω : Type v)
    [Preorder β] [Preorder Ω] [WellFoundedLT Ω] where
  T : ℕ → β → β
  ρ : State H → β
  ρ_next : ∀ S, ρ S.next = T S.stage (ρ S)
  ρ_cong : ∀ X Y : State H, X.stage = Y.stage → X.localCap.top = Y.localCap.top →
    depth X.localCap = depth Y.localCap → ρ X = ρ Y
  ρ_step : ∀ (S : State H) (c : (canonicalAlgebra H).A) act, ρ (rmul S c act) < ρ S
  π : ℕ → β → Ω
  π_mono : ∀ n, StrictMono (π n)
  π_glue : ∀ n x, π (n+1) (T n x) = π n x

variable {β : Type u} {Ω : Type v} [Preorder β] [Preorder Ω] [WellFoundedLT Ω]

theorem LaverSteelRealization.local_aux (R : LaverSteelRealization H β Ω) (X : State H) :
    ∀ (m : ℕ) (Y : State H), X.stage = Y.stage → X.localCap.top = Y.localCap.top →
      depth X.localCap+(m+1) = depth Y.localCap → R.ρ X < R.ρ Y := by
  intro m
  induction m with
  | zero =>
    intro Y st top dep
    have pos := depth_pos X.localCap
    obtain ⟨act,step⟩ := gen_step Y (by omega)
    have eq : R.ρ X = R.ρ (rmul Y generator act) :=
      R.ρ_cong _ _ st top (by omega)
    rw [eq]
    exact R.ρ_step _ _ _
  | succ m ih =>
    intro Y st top dep
    have pos := depth_pos X.localCap
    obtain ⟨act,step⟩ := gen_step Y (by omega)
    exact lt_trans (ih (rmul Y generator act) st top (by omega)) (R.ρ_step _ _ _)

/-- The Laver–Steel form gives an ordinal depth realization. -/
def LaverSteelRealization.toRealization (R : LaverSteelRealization H β Ω) :
    OrdinalDepthRealization H β Ω where
  T := R.T
  ρ := R.ρ
  ρ_next := R.ρ_next
  ρ_local X Y st top lt := R.local_aux X (depth Y.localCap-depth X.localCap-1) Y st top (by omega)
  π := R.π
  π_mono := R.π_mono
  π_glue := R.π_glue

theorem LaverSteelRealization.block (R : LaverSteelRealization H β Ω) : SameCapBlock H :=
  R.toRealization.block

/-- Total Laver F plus a Laver–Steel realization gives rank existence. -/
theorem general_rank_of_F_and_laverSteel (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (R : LaverSteelRealization (leveled_of_F h) β Ω) :
    ∀ P, RawBLPWellFormed.Valid P → RawMacroLeaves.Ranked P :=
  general_rank_of_F_and_realization h R.toRealization

#print axioms gen_step
#print axioms LaverSteelRealization.toRealization
#print axioms general_rank_of_F_and_laverSteel

end LogicUnity.CrossRepo.AppMovingOrdinalLaverSteel
