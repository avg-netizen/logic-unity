import LogicUnity.CrossRepo.PointerCoverThree

/-!
# One structural order for all normal bases with epsilon range
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open BOPath.Above.Product
open Alexander313.Carlson (coreBound)
variable {F : K → K} {T : ℕ → LogicUnity.TrackA.Raw.Pat}
variable {x y z a b c : K} {s t : Tri}

namespace Tri

def act (F : K → K) (j : Fin 3) (x y z : K) : K :=
  if j = 0 then max z (Term.op 0 x y)
  else if j = 1 then max z (Term.op 1 x y)
  else sectionAfter F x (max 1 y) z

def val (F : K → K) : Tri → K
  | .atom i => if i=0 then 0 else if i=1 then 1 else coreBound
  | .branch j x y z => act F j (val F x) (val F y) (val F z)

theorem act_le (n : Order.IsNormal F) (e : EpsilonRange F) (i : Fin 3)
    (h : x ≤ a) (k : y ≤ b) (l : z ≤ c) : act F i x y z ≤ act F i a b c := by
  unfold act
  split_ifs
  · exact max_le_max l (Term.op_le _ h k)
  · exact max_le_max l (Term.op_le _ h k)
  exact section_mono n e h (max_le_max le_rfl k) (zero_lt_one.trans_le (le_max_left ..)) l

theorem parts (n : Order.IsNormal F) (e : EpsilonRange F) (i : Fin 3) (x y z : K) :
    x ≤ act F i x y z ∧ y ≤ act F i x y z ∧ z ≤ act F i x y z := by
  have h (j : Fin 2) : x ≤ max z (Term.op j x y) ∧ y ≤ max z (Term.op j x y) ∧
      z ≤ max z (Term.op j x y) :=
    ⟨(Term.op_left j x y).trans (le_max_right ..),(Term.op_right j x y).trans (le_max_right ..),
      le_max_left ..⟩
  unfold act
  split_ifs
  · exact h _
  · exact h _
  obtain ⟨l,k⟩ := (section_tail n e x (max 1 y) _).mp ⟨z,rfl⟩
  exact ⟨l.le,(le_max_right ..).trans (reach_coeff n e k),
    (section_normal n e _ _).strictMono.le_apply⟩

theorem Emb.mono (h : Emb s t) (n : Order.IsNormal F) (e : EpsilonRange F) :
    s.val F ≤ t.val F := by
  induction h with
  | atom => exact le_rfl
  | match3 _ _ _ p q r => exact act_le n e _ p q r
  | one _ p => exact p.trans (parts n e _ _ _ _).1
  | two _ p => exact p.trans (parts n e _ _ _ _).2.1
  | three _ p => exact p.trans (parts n e _ _ _ _).2.2

def plug : Term (Leaf Tri) → Tri
  | .atom (i,t) => if i = 0 then .atom 0 else if i = 1 then .atom 1 else t
  | .pair j x y => .branch (Fin.castSucc j) (plug x) (plug y) (.atom 0)

theorem plug_val (F : K → K) (v : Term (Leaf Tri)) :
    (plug v).val F = v.value (amountOf (val F)) := by
  induction v with
  | atom q =>
    rcases q with ⟨i,t⟩
    fin_cases i <;> rfl
  | pair j x y h k =>
    rw [plug,val,h,k,Term.value]
    have q (z : K) : max (val F (.atom 0)) z = z := max_eq_right zero_le
    fin_cases j <;> exact q _
end Tri

#print axioms Tri.Emb.mono
#print axioms Tri.plug_val

end
end LogicUnity.CrossRepo.PointerCover.Stack
