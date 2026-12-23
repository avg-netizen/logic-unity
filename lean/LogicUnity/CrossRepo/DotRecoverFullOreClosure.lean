import LogicUnity.CrossRepo.DotRecoverFullOreAge
import Mathlib.Data.Fintype.Basic
namespace LogicUnity.CrossRepo.DotRecoverFullOreClosure
open Function DotRecoverFullOreAge
variable {K α β M : Type*} [LinearOrder α] [LinearOrder β]
variable {A : Action K α} {B : Action K β} (S : Shared A B M)

def Localized (x : α) : Prop := ∃ a m,A.act a x=S.left m

theorem contains_base (a : K) (m : M) : Localized S (S.left m) :=
  ⟨a,S.map a m,S.left_act a m⟩

theorem forward (a : K) {x : α} (H : Localized S x) : Localized S (A.act a x) := by
  obtain ⟨b,m,E⟩:=H
  exact ⟨A.app a b,S.map a m,by rw [A.braid,E,S.left_act]⟩

theorem inverse (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (a : K) {x : α} (H : Localized S (A.act a x)) : Localized S x := by
  obtain ⟨b,m,E⟩:=H
  exact ⟨comp b a,m,by rw [C,E]⟩

/-- Every finite family of denominators has a common left
multiple, using the Laver braid identity. No cancellation of
maps on a merely cofinal subset is assumed. -/
theorem common_denominator (A : Action K α) [Nonempty K] (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (l : List K) :
    ∃ c,∀ a∈l,∃ b,∀ x,A.act c x=A.act b (A.act a x) := by
  induction l with
  | nil => exact ⟨Classical.choice inferInstance,by simp⟩
  | cons a l IH =>
    obtain ⟨c,H⟩:=IH
    refine ⟨comp c a,fun d D=>?_⟩
    rcases List.mem_cons.mp D with rfl|D
    · exact ⟨c,C c d⟩
    · obtain ⟨b,E⟩:=H d D
      refine ⟨comp (A.app c a) b,fun x=>?_⟩
      rw [C,C,←A.braid,E]

/-- A finite tuple in the localization is sent into the shared
base by ONE code, not one separate code per coordinate. The
denominator is constructed from the witnesses and braid law. -/
theorem common_image {ι : Type} [Fintype ι] [Nonempty K]
    (comp : K→K→K) (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (x : ι→α) (H : ∀ i,Localized S (x i)) :
    ∃ c,∀ i,∃ m,A.act c (x i)=S.left m := by
  classical
  choose a m E using H
  obtain ⟨c,L⟩:=common_denominator A comp C ((Finset.univ : Finset ι).toList.map a)
  refine ⟨c,fun i=>?_⟩
  have M : a i∈(Finset.univ : Finset ι).toList.map a :=
    List.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨b,B⟩:=L (a i) M
  exact ⟨S.map b (m i),by rw [B,E,S.left_act]⟩

/-- Range signatures also transfer on the entire localization,
without requiring that the two points use the same denominator. -/
theorem localized_range_family (p : S.Fraction) (a : K) :
    S.leftFrac p∈Set.range (A.act a)↔S.rightFrac p∈Set.range (B.act a) := by
  rw [A.range_eq,B.range_eq,←S.apps,←S.act_leftFrac,←S.act_leftFrac,←S.act_rightFrac,←S.act_rightFrac,S.frac_eq]

#print axioms forward
#print axioms inverse
#print axioms common_denominator
#print axioms common_image
#print axioms localized_range_family
end LogicUnity.CrossRepo.DotRecoverFullOreClosure
