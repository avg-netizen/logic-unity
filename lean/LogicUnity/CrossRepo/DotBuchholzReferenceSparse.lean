
import LogicUnity.CrossRepo.DotDoubleTreeLiveParentSync

/-! Linearize any finite forest by putting its genuine vertices on sparse
pins of an affine history. The ghost pins are discarded after deriving the
existing DFS order, so convexity is inherited, not a new axiom. -/
namespace LogicUnity.CrossRepo.DotBuchholzReference
open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO DotDoubleTreeLiveParent
open Relation

variable {n : ℕ} (R : Fin n → Fin n → Prop) (hR : IsForest R)

noncomputable def pred (x : Fin n) : Finset (Fin n) := by classical exact Finset.univ.filter fun y => R y x
noncomputable def depth (x : Fin n) := (pred R x).card
noncomputable def grade (x : Fin n) : ℕ := depth R x*(n+1)+x.val
noncomputable def pin (x : Fin n) : ℕ := 2^(grade R x+2)

@[simp] theorem mem_pred {x y : Fin n} : y ∈ pred R x ↔ R y x := by classical simp [pred]

include hR
theorem depth_le {x y : Fin n} (h : R x y) : depth R x≤depth R y := by
  apply Finset.card_le_card
  intro u hu
  exact (mem_pred R).mpr (hR.trans ((mem_pred R).mp hu) h)

theorem depth_lt {x y : Fin n} (h : R x y) (ne : x≠y) : depth R x<depth R y := by
  have sub : pred R x ⊆ pred R y := fun _ hu =>
    (mem_pred R).mpr (hR.trans ((mem_pred R).mp hu) h)
  have mem : y∈pred R y := (mem_pred R).mpr (hR.refl _)
  have out : y∉pred R x := fun a => ne (hR.antisymm h ((mem_pred R).mp a))
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => out (eq.symm ▸ mem)⟩)

omit hR
theorem grade_lt_of_depth {x y : Fin n} (lt : depth R x<depth R y) : grade R x<grade R y := by
  calc grade R x < depth R x*(n+1)+(n+1) := Nat.add_lt_add_left (by have h := x.isLt; omega) _
    _ = (depth R x+1)*(n+1) := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ depth R y*(n+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ grade R y := Nat.le_add_right _ _

theorem grade_inj : Function.Injective (grade R) := by
  intro x y eq
  rcases lt_trichotomy (depth R x) (depth R y) with lt|hl|gt
  · exact ((grade_lt_of_depth R lt).ne eq).elim
  · apply Fin.ext
    unfold grade at eq
    rw [hl] at eq
    omega
  · exact ((grade_lt_of_depth R gt).ne eq.symm).elim

theorem pin_inj : Function.Injective (pin R) := by
  intro x y e
  apply grade_inj R
  have h := (Nat.pow_right_injective (by decide : 1<2)) e
  omega

theorem pin_pos (x : Fin n) : 0<pin R x := Nat.two_pow_pos _

theorem pin_gap {x y : Fin n} (g : grade R x<grade R y) : 2*pin R x≤pin R y := by
  unfold pin
  rw [← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def previous (x : Fin n) : Finset (Fin n) := by classical exact (pred R x).erase x

theorem mem_previous {x u : Fin n} : u∈previous R x ↔ R u x ∧ u≠x := by
  classical
  simp [previous,mem_pred,and_comm]

noncomputable def parent (x : Fin n) : Option (Fin n) := by
  classical
  exact if h : (previous R x).Nonempty then some (Classical.choose
    ((previous R x).exists_max_image (grade R) h)) else none

theorem parent_none {x : Fin n} (h : parent R x=none) : ¬(previous R x).Nonempty := by
  classical
  unfold parent at h
  split at h <;> simp_all

include hR
theorem parent_spec {x p : Fin n} (h : parent R x=some p) :
    p∈previous R x ∧ ∀ z∈previous R x, R z p := by
  classical
  unfold parent at h
  split at h
  · rename_i e
    have eq := Option.some.inj h
    have s := Classical.choose_spec ((previous R x).exists_max_image (grade R) e)
    rw [eq] at s
    refine ⟨s.1,?_⟩
    intro z hz
    rcases hR.bwd_linear ((mem_previous R).mp hz).1 ((mem_previous R).mp s.1).1 with h|h
    · exact h
    · by_cases ne : p=z
      · subst z; exact hR.refl _
      · exact ((not_lt_of_ge (s.2 z hz)) (grade_lt_of_depth R (depth_lt R hR h ne))).elim
  · simp at h

noncomputable def stepOf {x p : Fin n} (h : parent R x=some p) : CopyStep :=
    ⟨pin R p-1, pin R x-1, by
      have hp := (mem_previous R).mp (parent_spec R hR h).1
      have G := pin_gap R (grade_lt_of_depth R (depth_lt R hR hp.1 hp.2))
      have p0 := pin_pos R p
      have x0 := pin_pos R x
      omega⟩

noncomputable def maybeStep (x : Fin n) : Option CopyStep :=
  (parent R x).bind fun p =>
    if l : pin R p-1 < pin R x-1 then some ⟨_,_,l⟩ else none

private theorem maybeStep_none {x : Fin n} (h : parent R x=none) : maybeStep R x=none := by
  simp [maybeStep,h]

private theorem maybeStep_some {x p : Fin n} (h : parent R x=some p) :
    maybeStep R x=some (stepOf R hR h) := by
  have t : pin R p-1 < pin R x-1 := (stepOf R hR h).hlt
  simp only [maybeStep,h,Option.bind_some,dif_pos t]
  rfl

noncomputable def history : CopyHistory := (List.finRange n).filterMap (maybeStep R)

theorem step_parent_self {x p : Fin n} (h : parent R x=some p) :
    (stepOf R hR h).parent (pin R x)=some (pin R p) := by
  have hp := (mem_previous R).mp (parent_spec R hR h).1
  have G := pin_gap R (grade_lt_of_depth R (depth_lt R hR hp.1 hp.2))
  have p0 := pin_pos R p
  have x0 := pin_pos R x
  unfold CopyStep.parent
  simp only [stepOf]
  rw [if_pos (by omega)]
  congr 1; omega

theorem step_parent_other {x p y : Fin n} (h : parent R x=some p) (ne : y≠x) :
    (stepOf R hR h).parent (pin R y)=none := by
  unfold CopyStep.parent
  simp only [stepOf]
  have py := pin_pos R y
  rcases lt_trichotomy (grade R y) (grade R x) with lt|eq|gt
  · have G := pin_gap R lt
    rw [if_neg]; omega
  · exact (ne (grade_inj R eq)).elim
  · have G := pin_gap R gt
    rw [if_neg]; omega

#print axioms parent_spec
#print axioms step_parent_other


theorem history_at (x : Fin n) : histParent (history R) (pin R x) = (parent R x).map (pin R) := by
  classical
  have aux (xs : List (Fin n)) :
      histParent (xs.filterMap (maybeStep R)) (pin R x) =
        if x ∈ xs then (parent R x).map (pin R) else none := by
    induction xs with
    | nil => simp [histParent]
    | cons z zs ih =>
      by_cases eq : z=x
      · subst z
        cases H : parent R x with
        | none =>
          rw [List.filterMap_cons,maybeStep_none R hR H,ih]
          simp [H]
        | some p =>
          rw [List.filterMap_cons,maybeStep_some R hR H,histParent,step_parent_self R hR H]
          simp [H]
      · cases H : parent R z with
        | none =>
          rw [List.filterMap_cons,maybeStep_none R hR H,ih]
          simp [Ne.symm eq]
        | some p =>
          rw [List.filterMap_cons,maybeStep_some R hR H,histParent,step_parent_other R hR H (Ne.symm eq)]
          simpa [List.mem_cons,Ne.symm eq] using ih
  simpa [history] using aux (List.finRange n)

theorem ancestry_to_copy {x y : Fin n} (h : R x y) :
    CopyAnc (history R) (pin R x) (pin R y) := by
  have aux : ∀ (m : ℕ) (y : Fin n), depth R y=m → R x y →
      CopyAnc (history R) (pin R x) (pin R y) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro y eq h
      by_cases e : x=y
      · subst y; exact .refl
      have mem := (mem_previous R).mpr ⟨h,e⟩
      cases P : parent R y with
      | none => exact (parent_none R P ⟨x,mem⟩).elim
      | some p =>
        have spec := parent_spec R hR P
        have l := (mem_previous R).mp spec.1
        have small := (depth_lt R hR l.1 l.2).trans_eq eq
        exact .tail (ih _ small p rfl (spec.2 x mem))
          ((history_at R hR y).trans (by rw [P];rfl))
  exact aux _ _ rfl h

theorem copy_to_ancestry {x y : Fin n} (h : CopyAnc (history R) (pin R x) (pin R y)) :
    R x y := by
  have aux {i j : ℕ} (h : CopyAnc (history R) i j) :
      ∀ y : Fin n, j=pin R y → ∃ x : Fin n, i=pin R x ∧ R x y := by
    induction h with
    | refl =>
      intro y e
      exact ⟨y,e,hR.refl _⟩
    | @tail a b e last ih =>
      intro y eq
      rw [eq,history_at R hR y] at last
      cases P : parent R y with
      | none => simp [P] at last
      | some p =>
        have hb : a=pin R p := by simpa [P,eq_comm] using last
        obtain ⟨x,hx,r⟩ := ih p hb
        have l := (mem_previous R).mp (parent_spec R hR P).1
        exact ⟨x,hx,hR.trans r l.1⟩
  obtain ⟨x',h',r⟩ := aux h y rfl
  cases pin_inj R h'
  exact r

noncomputable def bound : ℕ := Finset.univ.sup (pin R)
noncomputable def chart : DerivedQiDiagram 1 := ⟨history R,bound R,fun _=>0⟩
theorem pin_bounded (x : Fin n) : pin R x≤bound R := Finset.le_sup (f:=pin R) (Finset.mem_univ x)

noncomputable def slot (x : Fin n) : Fin ((chart R).M+1) :=
  (pinPerm (chart R)).symm ⟨pin R x,Nat.lt_succ_of_le (pin_bounded R hR x)⟩

theorem slot_inj : Function.Injective (slot R hR) := by
  intro x y e
  apply pin_inj R
  exact congrArg Fin.val ((pinPerm (chart R)).symm.injective e)

theorem pin_at_slot (x : Fin n) :
    (pinAt (chart R) (slot R hR x)).val=pin R x := by
  exact congrArg Fin.val ((pinPerm (chart R)).apply_symm_apply _)

theorem slot_relation (x y : Fin n) :
    DerivedR1 (chart R).hist (chart R).M (chart R).lvl
      (slot R hR x).val (slot R hR y).val ↔ R x y := by
  have xx : (slot R hR x).val<(derivedPins (chart R).hist (chart R).M (chart R).lvl).length := by
    rw [derivedPins_length]; exact (slot R hR x).isLt
  have yy : (slot R hR y).val<(derivedPins (chart R).hist (chart R).M (chart R).lvl).length := by
    rw [derivedPins_length]; exact (slot R hR y).isLt
  have X : (derivedPins (chart R).hist (chart R).M (chart R).lvl)[(slot R hR x).val]'xx=pin R x :=
    pin_at_slot R hR x
  have Y : (derivedPins (chart R).hist (chart R).M (chart R).lvl)[(slot R hR y).val]'yy=pin R y :=
    pin_at_slot R hR y
  constructor
  · rintro (eq|⟨a,b,e⟩)
    · have e := slot_inj R hR (Fin.ext eq)
      subst y; exact hR.refl _
    · rw [X,Y] at e
      exact copy_to_ancestry R hR e
  · intro h
    exact .inr ⟨xx,yy,by rw [X,Y]; exact ancestry_to_copy R hR h⟩

#print axioms slot_relation

end LogicUnity.CrossRepo.DotBuchholzReference
