import LogicUnity.CrossRepo.ImageCoreCrossingEarly

/-!
# Transfinite depth witnessed on finite supports below each pivot
-/

namespace LogicUnity.CrossRepo.ImageCoreOrdinal

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Ordinal
open scoped Ordinal

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t w x y : Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable {α β γ θ δ : Ordinal.{u}}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-- At every smaller level find pins cofinally below the point.
Each pin comes with a finite support, still strictly below the
point, which forces that smaller level at its head under positive
copies. No uniform map or fixed lower parameter is required. -/
def Depth (α : Ordinal.{u}) (x : Ω) : Prop :=
  ∀ β < α, ∀ p < x, ∃ r, p < r ∧ r < x ∧ Pin r x ∧
    ∃ H : Finset Ω, r ∈ H ∧ (∀ z ∈ H, z < x) ∧
      ∀ f, PosCopy O H f → Depth β (f r)
termination_by α
decreasing_by assumption

def Forces (α : Ordinal.{u}) (a : Ω) (H : Finset Ω) :=
  a ∈ H ∧ ∀ f, PosCopy O H f → Depth reg α (f a)

theorem depth_iff : Depth reg α x ↔
    ∀ β < α, ∀ p < x, ∃ r, p < r ∧ r < x ∧ Pin r x ∧
      ∃ H, (∀ z ∈ H, z < x) ∧ Forces reg β r H := by
  rw [Depth]
  simp only [Forces,and_left_comm]

theorem Depth.zero (x : Ω) : Depth reg 0 x := by
  rw [Depth]
  exact fun _ e => (not_lt_of_ge (bot_le) e).elim

theorem Depth.mono (v : Depth reg α x) (l : β ≤ α) : Depth reg β x := by
  rw [depth_iff] at v ⊢
  exact fun _ q => v _ (q.trans_le l)

theorem Forces.here (h : Forces reg α a H) : Depth reg α a :=
  h.2 id (posCopy_of_copy (copy_id _ _))

theorem Forces.weaken (h : Forces reg α a H) (s : H ⊆ G) : Forces reg α a G :=
  ⟨s h.1,fun _ t => h.2 _ (posCopy_mono_subset t s)⟩

theorem Depth.height (h : Depth reg α a) (pa : p < a) :
    position p + ω ^ α ≤ position a := by
  induction α using Ordinal.limitRecOn generalizing a p with
  | zero =>
    rw [Ordinal.opow_zero]
    exact Order.succ_le_iff.mpr (position_strict pa)
  | add_one α ih =>
    apply accumulate_opow pa
    intro x k
    obtain ⟨r,i,j,_,_,_,v⟩ := (depth_iff reg).mp h _ (Order.lt_succ α) _ k
    exact ⟨r,j,ih (v.here reg) i⟩
  | limit α l ih =>
    have W := (Ordinal.isNormal_add_right (position p)).comp
      (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))
    apply (W.le_iff_forall_le l).mpr
    exact fun β k => ih β k (h.mono reg k.le) pa

#print axioms depth_iff
#print axioms Depth.zero
#print axioms Depth.mono
#print axioms Forces.here
#print axioms Depth.height

end LogicUnity.CrossRepo.ImageCoreOrdinal
