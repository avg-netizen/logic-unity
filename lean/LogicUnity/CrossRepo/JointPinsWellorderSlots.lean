import LogicUnity.CrossRepo.JointPinsWellorderLevels

/-!
# Fixed natural labels below every nonzero limit
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

def EmptyObj (a : Space o) := ∀ x, ¬objMem x a
def PowObj (a b : Space o) := ∀ x, objMem x b ↔ objSub x a

def NaturalClass (A : Universe o) :=
  ∀ b, belongs A b ↔ EmptyObj b ∨ ∃ a, objMem a b ∧ belongs A a ∧ PowObj a b

theorem empty_unique {a b : Space o} (u : EmptyObj a) (v : EmptyObj b) : a = b :=
  obj_ext fun x => iff_of_false (u x) (v x)

theorem pow_unique {a b c : Space o} (u : PowObj a b) (v : PowObj a c) : b = c :=
  obj_ext fun x => (u x).trans (v x).symm

theorem natural_unique {A B : Universe o} (a : NaturalClass A) (b : NaturalClass B)
    (d : Space o) : belongs A d ↔ belongs B d := by
  rw [a d,b d]
  apply or_congr Iff.rfl
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  exact and_congr (natural_unique a b y) Iff.rfl
termination_by d.val.rank
decreasing_by exact rank_lt_of_mem hy

theorem Form.empty (i : I) : Form (o := o) (J := J) (fun x _ => EmptyObj (x i)) := by
  unfold EmptyObj
  apply Form.allObj
  exact Form.neg (Form.member _ _)

theorem Form.power (i j : I) : Form (o := o) (J := J) (fun x _ => PowObj (x i) (x j)) := by
  unfold PowObj
  apply Form.allObj
  exact Form.iff (Form.member _ _) (Form.sub _ _)

theorem Form.natural (i : J) : Form (o := o) (I := I) (fun _ y => NaturalClass (y i)) := by
  unfold NaturalClass
  apply Form.allObj
  apply Form.iff (Form.hold _ _)
  apply Form.disj (Form.empty _)
  apply Form.exObj
  exact Form.conj (Form.member _ _) (Form.conj (Form.hold _ _) (Form.power _ _))

variable (ho : IsSuccLimit o)

include ho in
theorem finite_lt (n : ℕ) : (n : Ordinal.{u}) < o := by
  induction n with
  | zero => simpa using ho.pos
  | succ n ih => simpa [succ_eq_add_one] using ho.isSuccPrelimit.succ_lt ih

noncomputable def label (n : ℕ) : Space o :=
  levels o ⟨n,finite_lt ho n⟩

theorem label_injective : Function.Injective (label ho) := by
  intro i j h
  have e : (i : Ordinal.{u}) = j :=
    vonNeumann_injective (congrArg (fun a : Space o => a.val) h)
  exact_mod_cast e

theorem empty_label : EmptyObj (label ho 0) := by
  intro x
  change x.val ∉ V_ ((0 : ℕ) : Ordinal.{u})
  simp

theorem pow_label (n : ℕ) : PowObj (label ho n) (label ho (n+1)) := by
  intro x
  rw [sub_iff]
  change x.val ∈ V_ ((n+1 : ℕ) : Ordinal.{u}) ↔ x.val ⊆ V_ (n : Ordinal.{u})
  rw [Nat.cast_add,Nat.cast_one,vonNeumann_add_one,mem_powerset]

noncomputable def labels : Universe o := collect (fun x => ∃ n, label ho n = x)

theorem naturalClass : NaturalClass (labels ho) := by
  intro b
  unfold labels
  simp only [collected]
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact .inl (empty_label ho)
    | succ n =>
      exact .inr ⟨label ho n,(pow_label ho n _).mpr (fun _ t => t),⟨n,rfl⟩,pow_label ho n⟩
  rintro (u|⟨a,_,⟨n,rfl⟩,h⟩)
  · exact ⟨0,empty_unique (empty_label ho) u⟩
  exact ⟨n+1,pow_unique (pow_label ho n) h⟩

variable (e : Elementary o)

theorem fixed_labels : e (labels ho) = labels ho := by
  have h : NaturalClass (e (labels ho)) :=
    ((Form.natural ()).transfer e (Empty.elim : Empty → Space o) (fun _ => labels ho)).mp
      (naturalClass ho)
  exact class_ext (natural_unique h (naturalClass ho))

theorem fixed_label (n : ℕ) : low e (label ho n) = label ho n := by
  induction n with
  | zero =>
    exact empty_unique
      (((Form.empty ()).transfer e (fun _ => label ho 0) (Empty.elim : Empty → Universe o)).mp
        (empty_label ho)) (empty_label ho)
  | succ n ih =>
    have t : PowObj (low e (label ho n)) (low e (label ho (n+1))) :=
      ((Form.power (0 : Fin 2) 1).transfer e ![label ho n,label ho (n+1)]
        (Empty.elim : Empty → Universe o)).mp (pow_label ho n)
    rw [ih] at t
    exact pow_unique t (pow_label ho n)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.fixed_labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.fixed_label
