import LogicUnity.CrossRepo.OrdinalCoefficientChart

/-! Finite relative polynomials ordered from higher coefficients to
lower coefficients. A context retains the already fixed higher
coefficients while a lower coordinate runs through its ordinal phase. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

inductive PowerTail : ℕ → Type 1
  | source (u : O) : PowerTail 0
  | prepend {d : ℕ} (c : O) (tail : PowerTail d) : PowerTail (d+1)

noncomputable def PowerTail.eval : {d : ℕ} → PowerTail d → O → O
  | _,.source u,a => a*u
  | _,.prepend (d:=d) c t,a => nestedPower a d*c+t.eval a

noncomputable def PowerTail.floor : {d : ℕ} → PowerTail d → O
  | _,.source u => u
  | _,.prepend c t => max c t.floor

theorem PowerTail.protected (hR : presents (· ≤ 1) true R) {d : ℕ} (t : PowerTail d) :
    ProtectedPowerTail R d t.floor t.eval := by
  induction t with
  | source u=> exact ProtectedPowerTail.source hR 0 u
  | prepend c _ ih=> exact ih.grow hR c

inductive PowerContext : ℕ → ℕ → Type 1
  | hole (d : ℕ) : PowerContext d d
  | extend {d D : ℕ} (outer : PowerContext (d+1) D) (c : O) : PowerContext d D

noncomputable def PowerContext.floor : {d D : ℕ} → PowerContext d D → O
  | _,_,.hole _ => 0
  | _,_,.extend C c => max C.floor c

noncomputable def PowerContext.prefix : {d D : ℕ} → PowerContext d D → O → O
  | _,_,.hole _,_ => 0
  | _,_,.extend (d:=d) C c,a => C.prefix a+nestedPower a d*c

def PowerContext.plug : {d D : ℕ} → PowerContext d D → PowerTail d → PowerTail D
  | _,_,.hole _,t => t
  | _,_,.extend C c,t => C.plug (.prepend c t)

theorem PowerContext.plug_floor {d D : ℕ} (C : PowerContext d D) (t : PowerTail d) :
    (C.plug t).floor=max C.floor t.floor := by
  induction C with
  | hole => simp [PowerContext.plug,PowerContext.floor]
  | extend C c ih => simp only [PowerContext.plug,PowerContext.floor,ih,PowerTail.floor,max_assoc]

theorem PowerContext.plug_eval {d D : ℕ} (C : PowerContext d D) (t : PowerTail d) (a : O) :
    (C.plug t).eval a=C.prefix a+t.eval a := by
  induction C with
  | hole => simp [PowerContext.plug,PowerContext.prefix]
  | extend C c ih=> simp only [PowerContext.plug,PowerContext.prefix,ih,PowerTail.eval,add_assoc]

theorem PowerContext.prefix_eq_zero {d D : ℕ} (C : PowerContext d D) (h : C.floor=0) (a : O) :
    C.prefix a=0 := by
  induction C with
  | hole => rfl
  | extend C c ih =>
    have aux : max C.floor c≤0 := h.le
    have c0 := le_antisymm ((le_max_right C.floor c).trans aux) zero_le
    have D0 := le_antisymm ((le_max_left C.floor c).trans aux) zero_le
    simp [PowerContext.prefix,ih D0,c0]

theorem PowerContext.prefix_large {d D : ℕ} (C : PowerContext d D) (h : C.floor≠0)
    {a : O} (ea : (ω : O)^a=a) : a≤C.prefix a := by
  induction C with
  | hole => exact (h rfl).elim
  | @extend d D C c ih =>
    by_cases c0 : c=0
    · have hC : C.floor≠0 := by
        intro z
        apply h
        simp [PowerContext.floor,z,c0]
      simpa only [PowerContext.prefix,c0,mul_zero,add_zero] using ih hC
    · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero c0)) (nestedPower a d)
      rw [mul_one] at B
      exact (epsilon_lt_nestedPower ea d).le.trans (B.trans le_add_self)

noncomputable def PowerContext.top {d D : ℕ} (C : PowerContext d D) (c a : O) : O :=
  nestedPower a D*c+C.prefix a

theorem PowerContext.top_extend {d D : ℕ} (C : PowerContext (d+1) D) (c v a : O) :
    (C.extend v).top c a=C.top c a+nestedPower a d*v := by
  simp only [PowerContext.top,PowerContext.prefix,add_assoc]

theorem PowerContext.top_lower {d D : ℕ} (C : PowerContext d D) {c a : O}
    (ea : (ω : O)^a=a) (cp : 0<c) : a≤C.top c a := by
  have H := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a D)
  rw [mul_one] at H
  exact (epsilon_lt_nestedPower ea D).le.trans (H.trans le_self_add)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerTail.protected
#print axioms LogicUnity.CrossRepo.PowerContext.plug_eval
