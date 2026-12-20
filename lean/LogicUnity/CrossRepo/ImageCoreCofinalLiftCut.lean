import LogicUnity.CrossRepo.ImageCoreCofinalLiftGapTransfer

/-!
# A global cut obtained from a first open interval

A point x is a cut if no true row with a label below x has
a proper label at or above x. This is exactly the separation
condition needed for all intervals reached from x. If x is
the first point to support a prescribed positive diagram
in a half-open pinned interval, then x is a cut.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


def Cut (x : Ω) :=
  ∀ {zs : List Ω} {l : ℕ}, Fact zs l → l + 2 ≤ zs.length →
    (∃ z ∈ zs, z < x) → ∀ y ∈ zs.dropLast, y < x

theorem cut_of_stopped (s : Stopped x) : Cut x := fun h n e => Stopped.below s h n e

theorem Cut.first (s : Cut x) : First x := by
  rintro y ⟨z,h⟩
  have v := (triple_shape h).1
  exact lt_irrefl _ (s h (by simp) ⟨y,by simp,v⟩ x (by simp))

theorem Cut.safe (s : Cut x) (l : a < x) : Safe a x := by
  intro zs c n e h u
  have len := u.1
  have b := u.2
  have k := s h (by omega) ⟨a,List.mem_append_left _ (List.mem_of_head? e),l⟩
  rwa [List.dropLast_concat] at k

theorem Cut.low_type (s : Cut x) (low : ∀ z ∈ F, z < x)
    (t : Reach x b) (v : x ≤ y) (w : y ≤ b) :
    TerminalType F y = TerminalType F x := by
  funext xs l
  apply propext
  apply and_congr_right
  intro hx
  cases xs with
  | nil =>
    have no (z : Ω) : ¬ Fact ([] ++ [z]) l := by
      intro k
      have := (fact_shape k).2
      simp at this
      omega
    exact iff_of_false (no _) (no _)
  | cons p zs =>
    exact t.interval v w (s.safe (low _ (hx _ List.mem_cons_self))) rfl
      (fun _ i => low _ (hx _ i))

theorem Cut.separates (s : Cut x) (t : Reach x b) : Separates x (Set.Iic b) := by
  refine ⟨fun _ => s,?_⟩
  intro xs l low y z ay yb az zb
  have k : TerminalType xs.toFinset y = TerminalType xs.toFinset z :=
    (s.low_type (fun _ i => low _ (List.mem_toFinset.mp i)) t ay yb).trans
      (s.low_type (fun _ i => low _ (List.mem_toFinset.mp i)) t az zb).symm
  have v (w) : Fact (xs ++ [w]) l ↔ TerminalType xs.toFinset w xs l :=
    ⟨fun h => ⟨fun _ i => List.mem_toFinset.mpr i,h⟩,fun h => h.2⟩
  rw [v y,v z,k]

def PinRoom (G : Finset Ω) (x : Ω) := ∃ y, Pin x y ∧ Fits G x y

theorem PinRoom.earlier (u : PinRoom G x) (l : a < x) (p : Pin a b) (m : x ≤ b) :
    PinRoom G a := by
  obtain ⟨_,v,w⟩ := u
  exact ⟨b,p,(w.lower v l).mono le_rfl m⟩

theorem proper_gap (h : Fact zs l) (_n : l+2 ≤ zs.length) (e : ∃ z ∈ zs, z < x)
    (i : y ∈ zs.dropLast) (b : x ≤ y) :
    ∃ j, ∃ m : j+1 < zs.dropLast.length, zs.dropLast[j] < x ∧ x ≤ zs.dropLast[j+1] := by
  obtain ⟨a,r,t⟩ := e
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp r
  have z := (low_of_at (fact_shape h).1 v (Nat.zero_le _) le_rfl).trans_lt t
  let P (k : ℕ) := ∃ m : k < zs.dropLast.length, x ≤ zs.dropLast[k]
  have ne : ∃ k, P k := by
    obtain ⟨k,m,rfl⟩ := List.mem_iff_getElem.mp i
    exact ⟨k,m,b⟩
  obtain ⟨m,o⟩ := Nat.find_spec ne
  have pos : 0 < Nat.find ne := by
    by_contra! a
    have q : Nat.find ne = 0 := by omega
    rw [List.getElem_dropLast] at o
    exact z.not_ge (by simpa [q] using o)
  refine ⟨Nat.find ne - 1,by omega,?_,?_⟩
  · exact lt_of_not_ge (fun u => Nat.find_min ne (show Nat.find ne - 1 < Nat.find ne by omega)
      ⟨by omega,u⟩)
  simpa only [Nat.sub_add_cancel pos] using o

theorem PinRoom.cross (u : PinRoom G x) (h : Fact zs l)
    (n : l+2 ≤ zs.length) (e : ∃ z ∈ zs, z < x) (i : y ∈ zs.dropLast) (b : x ≤ y) :
    ∃ a, a < x ∧ Reach a x ∧ PinRoom G a := by
  obtain ⟨j,m,k,v⟩ := proper_gap h n e i b
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have last : Fact (zs.dropLast ++ [zs.getLast ne]) l := by
    rw [List.dropLast_append_getLast ne]; exact h
  have len : l < zs.dropLast.length := by rw [List.length_dropLast]; omega
  have t : Pin (zs[0]) (zs[l]) :=
    ⟨_,pivot_triple h n (List.getLast?_eq_some_getLast ne)⟩
  have pw := (List.pairwise_append.mp (fact_shape last).1).1
  have z := (low_of_at pw (show j < zs.dropLast.length by omega) (Nat.zero_le _) le_rfl).trans_lt k
  rw [List.getElem_dropLast] at z
  have r := (reach_member h n i).trim z.le b
  obtain ⟨q,p,g⟩ := u
  have a := gap_transfer last len j m ((g.lower p k).mono le_rfl v)
  rw [List.getElem_dropLast,List.getElem_dropLast] at a
  exact ⟨_,z,r,_,t,a⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.separates
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinRoom.cross
