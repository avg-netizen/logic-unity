import LogicUnity.CrossRepo.ProtectedSuccessorTowerReflection

/-! A reusable stack of proper old coefficients above the fixed
double-omega tower. Lowering the first open exponent adds a
single coefficient at the end, without rebuilding the geometry. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

namespace SuccessorTowerStack

noncomputable def eval (i : ℕ) : List O→O→O
  | [],_=>0
  | c::cs,a=>nextExponentScalar (i+cs.length+2) c a+eval i cs a

noncomputable def floor : List O→O
  | []=>0
  | c::cs=>max c (floor cs)

@[simp] theorem eval_nil (i : ℕ) (a : O) : eval i [] a=0 := rfl

@[simp] theorem floor_nil : floor []=0 := rfl

theorem eval_snoc (i : ℕ) (cs : List O) (c a : O) :
    eval i (cs++[c]) a=eval (i+1) cs a+nextExponentScalar (i+2) c a := by
  induction cs with
  | nil=>simp [eval]
  | cons w cs ih=>
    simp only [List.cons_append,eval,List.length_append,List.length_singleton,ih,add_assoc]
    rw [show i+(cs.length+(1+2))=i+(1+(cs.length+2)) by omega]

theorem floor_snoc (cs : List O) (c : O) : floor (cs++[c])=max (floor cs) c := by
  induction cs with
  | nil=>simp [floor,zero_le]
  | cons w cs ih=>simp only [List.cons_append,floor,ih,max_assoc]

theorem eval_zero_of_floor (cs : List O) (i : ℕ) (a : O) (F : floor cs=0) : eval i cs a=0 := by
  induction cs with
  | nil=>rfl
  | cons w cs ih =>
    have h : max w (floor cs)=0 := F
    have wz : w=0 := le_antisymm ((le_max_left _ _).trans_eq h) zero_le
    have cz : floor cs=0 := le_antisymm ((le_max_right _ _).trans_eq h) zero_le
    simp only [eval,wz,nextExponentScalar,mul_zero,zero_add,ih cz]

theorem source_le_eval_of_floor (cs : List O) (i : ℕ) {a : O}
    (ea : (ω:O)^a=a) (nz : floor cs≠0) : a≤eval i cs a := by
  induction cs with
  | nil=>exact (nz rfl).elim
  | cons w cs ih=>
    by_cases wz : w=0
    · subst w
      have n : floor cs≠0 := by simpa only [floor,max_eq_right zero_le] using nz
      simpa only [eval,nextExponentScalar,mul_zero,zero_add] using ih n
    · exact (nextExponentScalar_low ea (pos_of_ne_zero wz)).le.trans le_self_add

theorem protect (hR : presents (·≤1) true R) (cs : List O) (i : ℕ)
    {N D : ℕ} {p : O} {V : O→O} (T : ProtectedSuccessorTowerTail R N D (i+2) p V) :
    ProtectedSuccessorTowerTail R N D (i+cs.length+2) (max (floor cs) p) (fun a=>eval i cs a+V a) := by
  induction cs with
  | nil=>simpa only [List.length_nil,Nat.add_zero,floor_nil,max_eq_right zero_le,eval_nil,zero_add] using T
  | cons c cs ih=>
    have A := ih.prepend hR (by omega : 2 ≤ i+cs.length+2) c
    simpa only [List.length_cons,eval,floor,max_assoc,add_assoc,
      show i+(cs.length+1)+2=i+cs.length+2+1 by omega] using A

end SuccessorTowerStack
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.SuccessorTowerStack.protect
