import LogicUnity.CrossRepo.ImageCoreTerminal

/-!
# Terminal signs on intervals carried by a single true triple

Every proper point of a nontrivial fact admits local positive
copying back to the head. If the head does not reach a, all
suitable continuations stay below a except for their last point.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


def Reach (a b : Ω) := a ≤ b ∧ Local a a b

theorem Reach.trans (k : Reach a b) (h : Reach b c) : Reach a c :=
  ⟨k.1.trans h.1,k.2.trans (h.2.mono k.1 le_rfl le_rfl)⟩

theorem Reach.trim (k : Reach a b) (h : a ≤ c) (t : c ≤ b) : Reach a c :=
  ⟨h,k.2.mono le_rfl le_rfl t⟩

theorem triple (h : Fact [a,b,c] 1) : Reach a b := by
  have q := (fact_shape h).1
  have r : a < b := (List.pairwise_cons.mp q).1 b List.mem_cons_self
  exact ⟨r.le,fun F u => posCopy_Iio_of_fact h (by simp) F u⟩

theorem pin_local (h : Fact zs l) (t : i+l+1 < zs.length) :
    Local (zs[0]'(by omega)) (zs[i]'(by omega)) (zs[i+l]'(by omega)) :=
  fun _ u => pin_copy h t u

theorem reach_at (h : Fact zs l) (v : l+1 < zs.length)
    (t : i+1 < zs.length) : Reach (zs[0]'(by omega)) (zs[i]'(by omega)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have w := (fact_shape h).1
    refine ⟨low_of_at w (by omega) (Nat.zero_le _) le_rfl,?_⟩
    rcases le_or_gt i l with e|e
    · have g := pin_local (i:=0) h (by omega)
      simp only [Nat.zero_add] at g
      exact g.mono le_rfl le_rfl (low_of_at w (by omega) e le_rfl)
    have k := (fact_shape h).2.1
    have g := pin_local (i:=i-l) h (by omega)
    simp only [Nat.sub_add_cancel e.le] at g
    exact (ih (i-l) (by omega) (by omega)).2.trans g

theorem reach_member (h : Fact zs l) (v : l+1 < zs.length)
    (z : p ∈ zs.dropLast) : Reach (zs[0]'(by omega)) p := by
  obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp z
  rw [List.length_dropLast] at t
  rw [List.getElem_dropLast]
  exact reach_at h v (by omega)

theorem safe_of_stop (b : p ≤ a) (s : ¬ Reach p a) : Safe p a := by
  intro xs c l e h t x v
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp e
  have k : l+1 < ((p :: w) ++ [c]).length := by have := t.1;have := t.2;omega
  have g : Reach p x := reach_member h k (by rw [List.dropLast_concat];exact v)
  exact lt_of_not_ge fun u => s (g.trim b u)

theorem Reach.interval (k : Reach a b) (e : a ≤ c) (v : c ≤ b) (u : Safe p a)
    (head : xs.head? = some p) (l' : ∀ y ∈ xs, y < a) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [a]) l :=
  Local.constant le_rfl e (k.trim e v).2 (.of_le e) u head l'

theorem triple_interval (h : Fact [a,b,t] 1) (e : a ≤ c) (v : c ≤ b)
    (s : ¬Reach p a) (head : xs.head? = some p) (l' : ∀ y ∈ xs, y < a) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [a]) l :=
  (triple h).interval e v (safe_of_stop (l' p (List.mem_of_head? head)).le s) head l'


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Reach.trans
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Reach.trim
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.triple
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.pin_local
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.reach_at
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.reach_member
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.safe_of_stop
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Reach.interval
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.triple_interval
