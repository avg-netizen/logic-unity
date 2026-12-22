import LogicUnity.CrossRepo.JointPinsWellorderIterateFormula

/-!
# Defining levels and evaluation in the ordinary membership language
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {I K : Type}
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

variable (ho)

noncomputable def levelFormula : membership.Formula Unit := (named_levels ho).choose

def Level (x : M) := (levelFormula ho).Realize (fun _ => x)

theorem level_space (x : Space o) : Level ho x ↔ ∃ i, V i = x :=
  ((named_levels ho).choose_spec (fun _ => x)).trans in_hierarchy

theorem level_point (i : O) : Level ho (V i) := (level_space ho _).mpr ⟨i,rfl⟩

theorem Shared.level (i : I) :
    Shared (M:=M) (N:=N) (fun x => Level ho (x i)) (fun x => Level ho (x i)) :=
  Shared.read (levelFormula ho) (fun _ => i)

theorem map_level (e : M ↪ₑ[membership] N) (x : M) : Level ho x ↔ Level ho (e x) :=
  (Shared.level ho ()).transfer e (fun _ => x)

/-- If a code has a level as its value, read it. In the other case
keep the input. This makes every code total on levels. -/
def AtLevel (c x y : Space o) :=
  ∃ r, read c x = r ∧
    ((belongs (hierarchy o) r ∧ r = y) ∨ (¬belongs (hierarchy o) r ∧ x = y))

include ho in
theorem plain_atLevel (i k l : I) :
    Plain (o:=o) (fun a => AtLevel (a i) (a k) (a l)) := by
  unfold AtLevel
  apply Plain.exObj
  apply Plain.conj
  · exact (Form.value _ _ _).plain (fun _ : Unit => hierarchy o) (fun _ => named_levels ho)
  have h : Plain (o:=o)
      (fun x : I ⊕ Unit → Space o => belongs (hierarchy o) (x (.inr ()))) :=
    Plain.rename (named_levels ho) (fun _ => (Sum.inr () : I ⊕ Unit))
  exact Plain.disj (h.conj (.eq _ _)) (h.neg.conj (.eq _ _))

noncomputable def runFormula : membership.Formula (Fin 3) :=
  (plain_atLevel ho (0 : Fin 3) 1 2).choose

def Run (c x y : M) := (runFormula ho).Realize ![c,x,y]

theorem run_space (c x y : Space o) : Run ho c x y ↔ AtLevel c x y :=
  (plain_atLevel ho (0 : Fin 3) 1 2).choose_spec ![c,x,y]

theorem Shared.run (i k l : I) :
    Shared (M:=M) (N:=N) (fun x => Run ho (x i) (x k) (x l))
      (fun x => Run ho (x i) (x k) (x l)) := by
  have t := Shared.read (M:=M) (N:=N) (runFormula ho) ![i,k,l]
  simp only [tupleThree] at t
  exact t

theorem map_run (e : M ↪ₑ[membership] N) (a b c : M) :
    Run ho a b c ↔ Run ho (e a) (e b) (e c) :=
  (Shared.run ho (0 : Fin 3) 1 2).transfer e ![a,b,c]

theorem run_at {c : Space o} {i k : O} (h : read c (V i) = V k) :
    Run ho c (V i) (V k) :=
  (run_space ho _ _ _).mpr ⟨_,h,.inl ⟨in_hierarchy.mpr ⟨_,rfl⟩,rfl⟩⟩

theorem run_unique {c x y b : Space o} (h : Run ho c x y) (t : Run ho c x b) : y = b := by
  obtain ⟨_,rfl,h⟩ := (run_space ho _ _ _).mp h
  obtain ⟨_,rfl,t⟩ := (run_space ho _ _ _).mp t
  rcases h with ⟨v,rfl⟩|⟨v,rfl⟩ <;> rcases t with ⟨k,rfl⟩|⟨k,rfl⟩ <;> first | rfl | contradiction

theorem run_total (c x : Space o) (h : Level ho x) : ∃ y, Level ho y ∧ Run ho c x y := by
  by_cases e : belongs (hierarchy o) (read c x)
  · exact ⟨_,(level_space ho _).mpr (in_hierarchy.mp e),
      (run_space ho _ _ _).mpr ⟨_,rfl,.inl ⟨e,rfl⟩⟩⟩
  exact ⟨x,h,(run_space ho _ _ _).mpr ⟨_,rfl,.inr ⟨e,rfl⟩⟩⟩

#print axioms level_space
#print axioms Shared.level
#print axioms plain_atLevel
#print axioms run_space
#print axioms map_run
#print axioms run_unique
#print axioms run_total

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
