import LogicUnity.CrossRepo.ImageCoreCofinalLiftOrdinals
import Mathlib.SetTheory.Cardinal.Regular

/-!
# A triple whose roof is itself an active head

The set-sized construction produces a triple above the first
uncountable cut. Collapse two nested countable hulls containing the
cut and the triple. Pullback moves the cut strictly down, so a new
triple uses the two copies of the cut and the higher image of the
original head. At the same time the original triple is retained.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse

universe u v
variable {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
variable {Ω : Type v} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p x z : Λ} {A B C : Set Λ} {f g : Λ → Ω}
variable {a b c d : Ω}

theorem Collapse.le (k : Collapse B f) (m : Collapse C g) (sub : B ⊆ C) (i : z ∈ B) :
    f z ≤ g z := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    by_contra! t
    obtain ⟨x,j,e⟩ := k.init _ i _ t
    have xz := (k.lt_iff j i).mp (e.trans_lt t)
    exact (m.mono _ (sub j) _ (sub i) xz).not_ge (e.ge.trans (ih _ xz j))

def UncountableCut (p : Λ) :=
  ¬ (Set.Iio p).Countable ∧ ∀ x < p, (Set.Iio x).Countable

theorem UncountableCut.sub (k : UncountableCut p) (v : DiagramHull B) :
    ∃ x < p, x ∉ B := by
  by_contra! h
  exact k.1 (v.count.mono h)

theorem UncountableCut.collapse (reg : Reg Ω) (k : UncountableCut p)
    (u : ∀ x : Λ, ∃ y, x < y) (v : A.Countable) (ca : (Set.Iio a).Countable) :
    ∃ (B : Set Λ) (f : Λ → Ω), A ⊆ B ∧ p ∈ B ∧ DiagramHull B ∧ Collapse B f ∧ a < f p := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have h (x : Set.Iio a) := ih x.1 x.2 (ca.mono (fun _ l => l.trans x.2))
    choose L t w using h
    haveI := ca.to_subtype
    have count := Set.countable_iUnion (fun i => (w i).2.2.1.count)
    obtain ⟨B,sub,d⟩ := exists_diagramHull p ((v.union count).insert p)
    obtain ⟨f,m⟩ := d.collapse reg u
    have ip := sub (Set.mem_insert _ _)
    have high : a ≤ f p := by
      by_contra! l
      let i : Set.Iio a := ⟨_,l⟩
      have s : L i ⊆ B := fun _ j => sub (.inr (.inr (Set.mem_iUnion.mpr ⟨i,j⟩)))
      have e := w i
      exact (e.2.2.2.2.trans_le (e.2.2.2.1.le m s e.2.1)).false
    obtain ⟨x,l,j⟩ := k.sub d
    obtain ⟨C,q,y⟩ := exists_diagramHull x (d.count.insert x)
    obtain ⟨g,s⟩ := y.collapse reg u
    have bc : B ⊆ C := (Set.subset_insert _ _).trans q
    exact ⟨C,g,fun _ i => bc (sub (.inr (.inl i))),bc ip,y,s,
      high.trans_lt (m.moved s d bc ip k.2 (q (Set.mem_insert _ _)) l j)⟩

theorem Collapse.long_row (k : Collapse B f) (m : Collapse C g) (v : DiagramHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : UncountableCut p) (j : z ∈ B) (l : p < z)
    (w : f p < g p) : Fact [f p,g p,g z] 1 := by
  refine (triple_iff w (m.mono _ (bc i) _ (bc j) l)).mpr ?_
  intro F u low
  obtain ⟨h,t,r,e⟩ := k.pull_below m v bc i s.2 j low
  exact ⟨h,posCopy_of_copy t,e _ i u,fun _ o => (r _ o).trans_le (k.le m bc j)⟩

theorem UncountableCut.roofs (reg : Reg Ω) (k : UncountableCut p)
    (u : ∀ x : Λ, ∃ y, x < y) (v : A.Countable) (ca : (Set.Iio a).Countable) :
    ∃ (C : Set Λ) (g : Λ → Ω) (r : Ω), A ⊆ C ∧ p ∈ C ∧ DiagramHull C ∧ Collapse C g ∧
      a < r ∧ r < g p ∧ ∀ z ∈ A, p < z → Fact [r,g p,g z] 1 := by
  obtain ⟨B,f,sub,i,d,m,l⟩ := k.collapse reg u v ca
  obtain ⟨x,h,j⟩ := k.sub d
  obtain ⟨C,q,y⟩ := exists_diagramHull x (d.count.insert x)
  obtain ⟨g,s⟩ := y.collapse reg u
  have bc : B ⊆ C := (Set.subset_insert _ _).trans q
  have w := m.moved s d bc i k.2 (q (Set.mem_insert _ _)) h j
  exact ⟨C,g,_,sub.trans bc,bc i,y,s,l,w,fun _ z t => m.long_row s d bc i k (sub z) t w⟩

open Ordinal Cardinal in
theorem uncountable_ordinal : UncountableCut (ω₁ : Ordinal.{0}) := by
  constructor
  · intro t
    have h := Cardinal.mk_le_aleph0_iff.mpr t.to_subtype
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0] at h
    exact (Cardinal.lt_omega_iff_card_lt.mpr (Cardinal.lt_aleph_one_iff.mpr h)).false
  intro x l
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp l)

theorem active_roof (reg : Reg Ω) (ca : (Set.Iio a).Countable) :
    ∃ r s x y z : Ω, a < r ∧ (Set.Iio z).Countable ∧ Fact [x,y,z] 1 ∧
      Fact [r,s,x] 1 ∧ Fact [r,s,y] 1 ∧ Fact [r,s,z] 1 := by
  obtain ⟨p,k⟩ : ∃ p : Ordinal.{0}, UncountableCut p := ⟨_,uncountable_ordinal⟩
  obtain ⟨x,y,z,l,h⟩ := SetHull.above p
  have xy := (triple_shape h).1
  have yz := (triple_shape h).2
  obtain ⟨C,g,r,sub,_,d,m,b,_,u⟩ :=
    k.roofs (A:={x,y,z}) reg (reg_nomax reg_ordinal) (by simp) ca
  have ix : x ∈ ({x,y,z} : Set Ordinal.{0}) := by simp
  have iy : y ∈ ({x,y,z} : Set Ordinal.{0}) := by simp
  have iz : z ∈ ({x,y,z} : Set Ordinal.{0}) := by simp
  have fct := (m.facts [x,y,z] 1 (by simp [sub ix,sub iy,sub iz])).mp h
  exact ⟨r,g p,g x,g y,g z,b,m.small d (sub iz),fct,u _ ix l,u _ iy (l.trans xy),
    u _ iz (l.trans (xy.trans yz))⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UncountableCut.roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.active_roof
