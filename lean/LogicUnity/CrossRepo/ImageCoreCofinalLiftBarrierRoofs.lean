import LogicUnity.CrossRepo.ImageCoreCofinalLiftBarrierExtension

/-!
# Descent of terminal rows to the first roof outside the component

Until another placement becomes available, every true terminal
row over the protected lower labels holds at the first point past
the end of the component. Its terminal type therefore contains
all subsequent types up to and including the next placement.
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


def Transfers (b x z p : Ω) :=
  ∀ ⦃xs : List Ω⦄ ⦃l : ℕ⦄, xs ≠ [] → (∀ y ∈ xs, b ≤ y ∧ y < x) →
    Refl (BelowR Fact z) xs z l → Refl (BelowR Fact p) xs p l

namespace Transfers

theorem basic (s : Transfers b x z p) (xp : x ≤ p) (v : ∀ y ∈ xs, b ≤ y ∧ y < x)
    (h : Basic (BelowR Fact z) z (xs ++ [z]) l) : Basic (BelowR Fact p) p (xs ++ [p]) l := by
  obtain ⟨k,u,r⟩ := h
  have ne : xs ≠ [] := by
    rintro e
    have := k.2.1
    have j := k.2.2
    simp [e] at j
    omega
  refine ⟨shape_smaller k (fun _ i => ((v _ i).2.trans_le xp)),?_,?_⟩
  · rw [List.dropLast_concat] at u ⊢
    exact s ne v u
  intro t m
  have g : xs.length = 5 := by simp at m;omega
  obtain ⟨a,w⟩ := r t (by simpa using m)
  rw [List.drop_append_of_le_length (by omega)] at a w ⊢
  have q (y) (j : y ∈ xs.drop 3) := v y (List.mem_of_mem_drop j)
  refine ⟨shape_smaller a (fun _ i => ((q _ i).2.trans_le xp)),?_⟩
  rw [List.dropLast_concat] at w ⊢
  exact s (by intro e;have := congrArg List.length e;simp [g] at this) q w

theorem down (r : Transfers b x z p) (s : Cut x) (xp : x ≤ p)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) : Fact (xs ++ [p]) l := by
  let A : Set (List Ω × ℕ) := {u | ∃ w : List Ω, u.1 = w ++ [p] ∧
    (∀ a ∈ w, b ≤ a ∧ a < x) ∧ Fact (w ++ [z]) u.2}
  suffices t : A ≤ Φ (BelowR Fact p) p A from
    coinduct p A t (xs ++ [p],l) ⟨xs,rfl,lim,h⟩
  rintro ⟨_,n⟩ ⟨w,rfl,v,k⟩
  obtain ⟨p,m⟩ := fact_unfold (c:=z) (by simp) k
  refine ⟨by simp,r.basic xp v p,?_⟩
  intro a us j
  have len : w.length = 2*n := by simpa using a.1
  have step := a.2
  have sz : Suitable (w ++ [z]) n := ⟨by simp [len],step⟩
  obtain ⟨ys,y,f⟩ := m sz us (req_change len (by omega) (before_last k) j)
  rw [final_eq len] at f
  have ne : w ≠ [] := by intro t; simp [t] at len; omega
  have i := List.head_mem ne
  have hd : w.head? = some (w.head ne) := List.head?_eq_some_head ne
  have e := expand_head (us:=us) (ys:=ys) (l:=n) (by omega) hd
  have suitable : Suitable (expand w us ys n ++ [z]) (n+us.length) :=
    ⟨by simp [expand_len len y.1],step.trans (Nat.le_add_right ..)⟩
  have low := s.safe (v _ i).2 e f suitable
  have high (a) (j : a ∈ expand w us ys n) : b ≤ a := by
    have pw := (List.pairwise_append.mp (fact_shape f).1).1
    obtain ⟨u,t,rfl⟩ := List.mem_iff_getElem.mp j
    have l := low_of_at pw t (Nat.zero_le _) le_rfl
    have g : (expand w us ys n)[0] = w.head ne := by
      rw [List.head?_eq_getElem?] at e
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans e)
    exact (v _ i).1.trans (g.ge.trans l)
  exact ⟨ys,answer_smaller len y (fun _ j => (low _ j).trans_le xp),_,final_eq len,fun _ j => ⟨high _ j,low _ j⟩,f⟩

end Transfers

theorem Resets.through (r : Resets b x z) (s : Cut x) (u : OpenReach x p) (bx : b ≤ x)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) : Fact (xs ++ [p]) l := by
  have v : Transfers b x z p := fun _ _ i j t => r.extend_refl s u bx i j t
  exact v.down s u.1 lim h

variable (reg : Reg Ω)

theorem FirstRoom.past (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (n : BeforeNextRoom reg d q z G F) (m : stepUp reg q < z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) :
    Fact (xs ++ [run reg q 2]) l :=
  (v.resets u k reg m n).through (v.cut reg) (u.open_two reg) v.above lim h

theorem FirstRoom.after_last (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (m : stepUp reg q < z) (lim : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [run reg q 2]) l) :
    ∃ y, stepUp reg q < y ∧ y < z ∧ Tests F d y ∧ PinRoom G y := by
  by_contra! n
  exact no (v.past reg u k n m lim h)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Transfers.down
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.through
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.past
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.after_last

