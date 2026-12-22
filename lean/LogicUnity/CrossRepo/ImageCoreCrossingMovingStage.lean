import LogicUnity.CrossRepo.ImageCoreCrossingMovingLoss

/-!
# Recovering the positive stage from a nonconstant movement boundary
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem StageChange.losses (u : StageChange reg b xs l) (w : FirstMovable reg a b)
    (c : Cut b) (bs : b < S) : LossCuts reg b S := by
  intro t k
  obtain ⟨f,_,_,_,lo,h,m,l,r,y,n⟩ := u.late reg w bs k ∅
  have e : ¬ Local b (f b) (f S) := by
    intro j
    apply n
    cases fxs : xs.map f with
    | nil =>
      rw [fxs] at y
      have s := (fact_shape y).2
      simp at s
      omega
    | cons p us =>
      rw [fxs] at y lo
      exact Local.change (h.trans l).le h.le (Local.of_le l.le) j
        (c.safe (lo p List.mem_cons_self)) rfl lo y
  obtain ⟨q,d,g,z⟩ := ImageCoreCrestNextLoss.exists_unitLoss_of_not_local reg e
  exact ⟨_,m.trans_le d,g.trans r,z,Cut.unit_after reg c z (h.le.trans d)⟩

theorem StageChange.next (u : StageChange reg b xs l) (w : FirstMovable reg a b)
    (v : Covers a S) (c : CutLimit S) (bs : b < S) : posNext b = S := by
  have cb : (Set.Iio b).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono (fun _ l => l.trans bs)
  refine ((posNext_spec reg cb).2.2.1 _
    (posCovers_mono_left bs.le (c.positive reg (signed_stage_cofinal reg)))).eq_of_not_lt ?_
  intro h
  obtain ⟨_,j,_,r,_⟩ := u.losses reg w (w.cut reg v c) bs _ h
  exact j.not_ge (r.bound reg cb).le

theorem FirstMovable.lift_or_loss (w : FirstMovable reg a b)
    (v : Covers a S) (c : CutLimit S) (bs : b < S) :
    (Separates b Set.univ ∧ Covers b S) ∨
    (a < b ∧ posNext b = S ∧ LossCuts reg b S ∧ ∃ xs l, StageChange reg b xs l) := by
  by_cases h : Separates b Set.univ
  · exact .inl ⟨h,h.covers bs⟩
  have k : Cut b := w.cut reg v c
  obtain ⟨xs,l,r⟩ := (stage_change_iff reg c k bs.le).mp h
  have m : a ≤ S := by
    by_contra! t
    obtain ⟨f,j,q⟩ := v {S}
    exact (q _ (by simp)).ne (j.2.1 _ (by simp) t)
  have l := (w.above reg m).lt_of_ne (fun e => h ((e ▸ w : FirstMovable reg b b).separates
    reg (e ▸ v) c))
  exact .inr ⟨l,r.next reg w v c bs,r.losses reg w k bs,_,_,r⟩

/-- At a failure of the next signed parameter, if the movement
threshold is strictly later and still internal, a single finite
list type witnesses losses cofinally in S. -/
theorem FirstMovable.obstruction (w : FirstMovable reg a b) (v : Covers a S)
    (n : ¬Covers (stepUp reg a) S) (c : CutLimit S) (ab : a < b) (bs : b < S) :
    posNext b = S ∧ LossCuts reg b S ∧ ∃ xs l, StageChange reg b xs l ∧
      ∀ t < S, ∀ F, ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧
        (∀ x ∈ xs, x < a → f x = x) ∧ ∃ z, t < z ∧ z < S ∧ Vanishes b z (xs.map f) l := by
  obtain ⟨_,u⟩|⟨_,h,k,xs,l,j⟩ := w.lift_or_loss reg v c bs
  · apply (n _).elim
    intro F
    obtain ⟨f,j,m⟩ := u F
    exact ⟨_,copy_param j (le_of_not_gt ((cov_step reg a).2 ab)),m⟩
  exact ⟨h,k,xs,l,j,fun _ l => j.vanishes reg w (w.cut reg v c) bs l⟩

#print axioms StageChange.losses
#print axioms StageChange.next
#print axioms FirstMovable.lift_or_loss
#print axioms FirstMovable.obstruction

end LogicUnity.CrossRepo.ImageCoreCofinalLift
