-- Origin: logic-lineages, module Proofs.Dec8.IV6EpsilonTermOrder; 164 of 194 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6BandTerms
import Proofs.N61.EpsilonBoundary

/-! # IV6EpsilonTermOrder

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`Proofs.Dec8.EpsTerm`, `val`, `IsAtom`, `Valid`, `lt`, `val_pos_of_ne_zero`, `val_zero_iff`, `compare_valid`,
`eq_transport`, `lt_transport`, `transfer_valid`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 3000000

universe u

inductive EpsTerm (ι : Type u) where
  | zero
  | eps (atom : ι)
  | node (head : EpsTerm ι) (coeff : ℕ) (tail : EpsTerm ι)

namespace EpsTerm

variable {ι : Type u}

noncomputable def val (f : ι → Ord) : EpsTerm ι → Ord
  | .zero => 0
  | .eps x => f x
  | .node e n r => (ω : Ord)^(e.val f)*n+r.val f

def IsAtom : EpsTerm ι → Prop
  | .eps _ => True
  | _ => False

def Valid (f : ι → Ord) : EpsTerm ι → Prop
  | .zero => True
  | .eps _ => True
  | .node e n r => e.Valid f ∧ r.Valid f ∧ 0<n ∧ r.val f < (ω : Ord)^e.val f ∧
      ¬(e.IsAtom ∧ n=1 ∧ r=.zero)

def lt [LT ι] : EpsTerm ι → EpsTerm ι → Prop
  | .zero,.zero => False
  | .zero,_ => True
  | _,.zero => False
  | .eps x,.eps y => x<y
  | .node e _ _,.eps y => e.lt (.eps y)
  | .eps x,.node e n r => (EpsTerm.eps x).lt e ∨
      (.eps x=e ∧ (1<n ∨ (1=n ∧ r≠.zero)))
  | .node e m r,.node f n s =>
      e.lt f ∨ (e=f ∧ (m<n ∨ (m=n ∧ r.lt s)))
termination_by a b => sizeOf a+sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

theorem val_pos_of_ne_zero {f : ι → Ord} (ef : ∀ x,(ω : Ord)^f x=f x)
    {t : EpsTerm ι} (ht : t.Valid f) (h : t≠.zero) : 0<t.val f := by
  cases t with
  | zero => exact False.elim (h rfl)
  | eps x => exact epsilon_pos (ef x)
  | node e n r => exact (opow_pos _ omega0_pos).trans_le (omega_term_ge_head _ ht.2.2.1 _)

theorem val_zero_iff {f : ι → Ord} (ef : ∀ x,(ω : Ord)^f x=f x)
    {t : EpsTerm ι} (ht : t.Valid f) : t.val f=0 ↔ t=.zero := by
  constructor
  · intro eq
    by_contra h
    exact (val_pos_of_ne_zero ef ht h).ne' eq
  · rintro rfl
    rfl

private theorem eps_view {f : ι → Ord} (ef : ∀ x,(ω : Ord)^f x=f x) (x : ι) :
    (.eps x : EpsTerm ι).val f = (ω : Ord)^(f x)*(1 : ℕ)+(0 : Ord) := by
  simp [val,ef x]

theorem compare_valid [LinearOrder ι] {f : ι → Ord} (mf : StrictMono f)
    (ef : ∀ x,(ω : Ord)^f x=f x) (t s : EpsTerm ι) (ht : t.Valid f) (hs : s.Valid f) :
    (t.val f<s.val f ↔ t.lt s) ∧ (t.val f=s.val f ↔ t=s) := by
  revert ht hs
  cases hT : t with
  | zero =>
    cases hS : s with
    | zero => intros; simp [lt,val]
    | eps y =>
      intro _ _
      have pos := epsilon_pos (ef y)
      exact ⟨iff_of_true pos (by simp [lt]),iff_of_false pos.ne (by simp)⟩
    | node e n r =>
      intro _ hs
      have pos := val_pos_of_ne_zero ef hs (by simp)
      exact ⟨iff_of_true pos (by simp [lt]),iff_of_false pos.ne (by simp)⟩
  | eps x =>
    cases hS : s with
    | zero =>
      intro _ _
      have pos := epsilon_pos (ef x)
      exact ⟨iff_of_false pos.not_gt (by simp [lt]),iff_of_false pos.ne' (by simp)⟩
    | eps y =>
      intro _ _
      exact ⟨by simpa [lt,val] using (mf.lt_iff_lt : f x<f y ↔ x<y),by simp only [val, EpsTerm.eps.injEq, mf.injective.eq_iff]⟩
    | node e n r =>
      intro ht hs
      obtain ⟨he,hr,hn,hR,proper⟩ := hs
      have H := compare_valid mf ef (.eps x) e ht he
      simp only [val] at H
      have vz := val_zero_iff ef hr
      have rz : 0<r.val f ↔ r≠.zero := by simpa only [pos_iff_ne_zero] using vz.not
      constructor
      · rw [eps_view ef x]
        change (ω : Ord)^f x*(1 : ℕ)+0 < ω^e.val f*n+r.val f ↔ _
        rw [compare_omega_terms Nat.one_pos hn (opow_pos _ omega0_pos) hR]
        simp only [lt, H.1, H.2, rz]
      · have diff : (.eps x : EpsTerm ι).val f≠(.node e n r : EpsTerm ι).val f := by
          intro eq
          rw [eps_view ef x] at eq
          change (ω : Ord)^f x*(1 : ℕ)+0=ω^e.val f*n+r.val f at eq
          obtain ⟨hv,hn',hr'⟩ := (eq_omega_terms Nat.one_pos hn (opow_pos _ omega0_pos) hR).mp eq
          have E := H.2.mp hv
          exact proper ⟨by rw [←E]; trivial,hn'.symm,vz.mp hr'.symm⟩
        exact iff_of_false diff (by simp)
  | node e n r =>
    cases hS : s with
    | zero =>
      intro ht _
      have pos := val_pos_of_ne_zero ef ht (by simp)
      exact ⟨iff_of_false pos.not_gt (by simp [lt]),iff_of_false pos.ne' (by simp)⟩
    | eps y =>
      intro ht hs
      obtain ⟨he,hr,hn,hR,proper⟩ := ht
      have H := compare_valid mf ef e (.eps y) he hs
      simp only [val] at H
      have vz := val_zero_iff ef hr
      constructor
      · rw [eps_view ef y]
        change (ω : Ord)^e.val f*n+r.val f < ω^f y*(1 : ℕ)+0 ↔ _
        rw [compare_omega_terms hn Nat.one_pos hR (opow_pos _ omega0_pos)]
        simp only [lt, Nat.not_lt_of_ge hn, not_lt_zero, and_false, or_false, H.1]
      · have diff : (.node e n r : EpsTerm ι).val f≠(.eps y : EpsTerm ι).val f := by
          intro eq
          rw [eps_view ef y] at eq
          change (ω : Ord)^e.val f*n+r.val f=ω^f y*(1 : ℕ)+0 at eq
          obtain ⟨hv,hn',hr'⟩ := (eq_omega_terms hn Nat.one_pos hR (opow_pos _ omega0_pos)).mp eq
          have E := H.2.mp hv
          exact proper ⟨by rw [E]; trivial,hn',vz.mp hr'⟩
        exact iff_of_false diff (by simp)
    | node g m d =>
      intro ht hs
      obtain ⟨he,hr,hn,hR,_⟩ := ht
      obtain ⟨hg,hd,hm,hD,_⟩ := hs
      have EF := compare_valid mf ef e g he hg
      have RT := compare_valid mf ef r d hr hd
      refine ⟨?_,?_⟩
      · simp only [val,lt,compare_omega_terms hn hm hR hD,EF.1,EF.2,RT.1]
      · simp only [val,eq_omega_terms hn hm hR hD,EF.2,RT.2,EpsTerm.node.injEq]
termination_by sizeOf t+sizeOf s
decreasing_by all_goals (simp_all; omega)

theorem eq_transport [LinearOrder ι] {f g : ι → Ord}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ x,(ω : Ord)^f x=f x) (eg : ∀ x,(ω : Ord)^g x=g x)
    {t s : EpsTerm ι} (ht : t.Valid f) (hs : s.Valid f) (ht' : t.Valid g) (hs' : s.Valid g) :
    t.val f=s.val f ↔ t.val g=s.val g :=
  (compare_valid mf ef t s ht hs).2.trans (compare_valid mg eg t s ht' hs').2.symm

theorem lt_transport [LinearOrder ι] {f g : ι → Ord}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ x,(ω : Ord)^f x=f x) (eg : ∀ x,(ω : Ord)^g x=g x)
    {t s : EpsTerm ι} (ht : t.Valid f) (hs : s.Valid f) (ht' : t.Valid g) (hs' : s.Valid g) :
    t.val f<s.val f ↔ t.val g<s.val g :=
  (compare_valid mf ef t s ht hs).1.trans (compare_valid mg eg t s ht' hs').1.symm

theorem transfer_valid [LinearOrder ι] {f g : ι → Ord}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ x,(ω : Ord)^f x=f x) (eg : ∀ x,(ω : Ord)^g x=g x)
    (t : EpsTerm ι) (ht : t.Valid f) : t.Valid g := by
  induction t with
  | zero => exact ht
  | eps x => exact ht
  | node e n r ihE ihR =>
    obtain ⟨he,hr,hn,hR,proper⟩ := ht
    have newE := ihE he
    have newR := ihR hr
    refine ⟨newE,newR,hn,?_,proper⟩
    cases r with
    | zero => exact opow_pos _ omega0_pos
    | eps a =>
      have cl : f a<e.val f := (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
        ((ef a).trans_lt hR)
      have moved : g a<e.val g := (lt_transport mf mg ef eg hr he newR newE).mp cl
      exact (eg a).symm.trans_lt ((Ordinal.isNormal_opow one_lt_omega0).strictMono moved)
    | node u k tail =>
      have cl : u.val f<e.val f := (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
        ((omega_term_ge_head _ hr.2.2.1 _).trans_lt hR)
      have moved : u.val g<e.val g :=
        (lt_transport mf mg ef eg hr.1 he newR.1 newE).mp cl
      exact (omega_term_lt_next_head _ k newR.2.2.2.1).trans_le <|
        (Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt moved)

end EpsTerm

end Proofs.Dec8
