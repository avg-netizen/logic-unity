import LogicUnity.CrossRepo.ImageCoreCofinalLiftBarrierTests

/-!
# Descent of all terminal rows before the next room

Until a strictly later copy of the prescribed diagram starts
beyond this component, every true row with proper labels in the
protected lower interval is true already at the cut. This
includes every stage of a completion request.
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


theorem Resets.down (r : Resets b x z) (s : Cut x) (bx : b ≤ x)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) : Fact (xs ++ [x]) l := by
  let A : Set (List Ω × ℕ) := {u | ∃ w : List Ω, u.1 = w ++ [x] ∧
    (∀ a ∈ w, b ≤ a ∧ a < x) ∧ Fact (w ++ [z]) u.2}
  suffices t : A ≤ Φ (BelowR Fact x) x A from
    coinduct x A t (xs ++ [x],l) ⟨xs,rfl,lim,h⟩
  rintro ⟨_,n⟩ ⟨w,rfl,v,k⟩
  obtain ⟨p,m⟩ := fact_unfold (c:=z) (by simp) k
  refine ⟨by simp,r.basic bx v p,?_⟩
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
  exact ⟨ys,answer_smaller len y low,_,final_eq len,fun _ j => ⟨high _ j,low _ j⟩,f⟩

variable (reg : Reg Ω)

theorem FirstRoom.descent (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (n : BeforeNextRoom reg d q z G F) (xz : x ≤ z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) : Fact (xs ++ [x]) l := by
  have c : Cut x := v.cut reg
  rcases lt_or_ge (stepUp reg q) z with m|m
  · exact (v.resets u k reg m n).down c v.above lim h
  have e := (c.separates (u.cover reg)).terminal (l:=l) (fun _ i => (lim _ i).2)
    xz m le_rfl (u.cover reg).1
  exact e.mp h

theorem FirstRoom.new_terminal (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (xz : x ≤ z) (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l)
    (m : ¬ Fact (xs ++ [x]) l) :
    ∃ y, stepUp reg q < y ∧ y < z ∧ Tests F d y ∧ PinRoom G y := by
  by_contra! a
  exact m (v.descent reg u k a xz lim h)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.down
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.descent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.new_terminal
