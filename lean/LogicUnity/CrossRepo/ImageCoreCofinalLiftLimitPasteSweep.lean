import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteTransfer

/-!
# Induction over the losses below the first crossing
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

def LossLimit (d : Ω) :=
  ∀ x < d, ∃ b, x < b ∧ b < d ∧ UnitLoss reg T b

def NoLossCrossing (r p : Ω) :=
  ∀ d, r < d → d < p → LossLimit reg d →
    ∀ x y z, r ≤ x → x < d → d ≤ z → ¬ Fact [x,y,z] 1

/-- Split off the maximal final interval containing no loss strictly before p. -/
theorem UnitLoss.last_interval (u : UnitLoss reg T r) (rp : r ≤ p) :
    ∃ d, r ≤ d ∧ d ≤ p ∧ (∀ x, d ≤ x → x < p → ¬UnitLoss reg T x) ∧
      (∀ x, r ≤ x → x < d → ∃ b, x ≤ b ∧ b < d ∧ UnitLoss reg T b) ∧
      (d < p → r < d ∧ LossLimit reg d) := by
  let A := {d | r ≤ d ∧ ∀ x, d ≤ x → x < p → ¬UnitLoss reg T x}
  have m : p ∈ A := ⟨rp,fun x h k => (k.not_ge h).elim⟩
  let d := wellFounded_lt.min A ⟨p,m⟩
  have M : d ∈ A := wellFounded_lt.min_mem _ _
  have l : d ≤ p := wellFounded_lt.min_le (s:=A) m
  have t : ∀ x, r ≤ x → x < d → ∃ b, x ≤ b ∧ b < d ∧ UnitLoss reg T b := by
    intro x h k
    by_contra! v
    apply k.not_ge
    apply wellFounded_lt.min_le (s:=A)
    exact ⟨h,fun z i j => (lt_or_ge z d).elim (v z i) (fun e => M.2 z e j)⟩
  refine ⟨d,M.1,l,M.2,t,?_⟩
  intro g
  have e := M.1.lt_of_ne fun k => M.2 r k.ge (k.trans_lt g) u
  refine ⟨e,?_⟩
  intro x h
  rcases lt_or_ge x r with y|y
  · exact ⟨r,y,e,u⟩
  obtain ⟨b,i,j,V⟩ := t x y h
  have s := cov_step reg b
  have v := le_of_not_gt (s.2 j)
  have k := v.lt_of_ne fun H => M.2 _ H.ge (H.trans_lt g) (V.step reg)
  exact ⟨_,i.trans_lt s.1,k,V.step reg⟩

def DescentThrough (r p : Ω) :=
  ∀ z x, r ≤ x → x ≤ p → DescendsTo D r z x ∧ PointDescent reg r z p x

theorem UnitLoss.sweep (u : UnitLoss reg T r) (s : NextCut D r)
    (rp : r ≤ p) (U : UnitLoss reg T p) (N : NoLossCrossing reg r p) :
    DescentThrough reg r p := by
  induction p using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h p ih =>
    obtain ⟨d,a,l,J,K,V⟩ := u.last_interval reg rp
    have old (z x) (h : r ≤ x) (m : x < d) :
        DescendsTo D r z x ∧ ∃ b < d, PointDescent reg r z b x := by
      obtain ⟨b,i,j,L⟩ := K x h m
      have e := j.trans_le l
      have R := ih b e (h.trans i) L (fun y w t => N y w (t.trans e)) z x h i
      exact ⟨R.1,b,j,R.2⟩
    have H (z) : DescendsTo D r z d := by
      intro y g f xs n o h
      apply descend_step_of_pointDescent reg s a g f _ o h
      intro t i j
      obtain ⟨b,k,v⟩ := (old z t i j).2
      exact ⟨b,k.trans_le g,v⟩
    intro z x g k
    rcases lt_or_ge x d with w|w
    · obtain ⟨L,b,i,Q⟩ := old z x g w
      exact ⟨L,Q.mono_bound reg (i.le.trans l)⟩
    rcases l.eq_or_lt with e|e
    · subst d
      obtain rfl := le_antisymm k w
      exact ⟨H z,pointDescent_of_floor reg (U.floor reg z) (H z)⟩
    obtain ⟨b,L⟩ := V e
    have B : LossBoundary reg r d :=
      ⟨s,b,L,N _ b e L,fun z x i j => (old z x i j).1⟩
    exact B.down reg (B.reach reg e.le J) U (H z) w k

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.last_interval
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.sweep
