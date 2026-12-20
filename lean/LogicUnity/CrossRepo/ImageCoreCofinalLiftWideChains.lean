import LogicUnity.CrossRepo.ImageCoreCofinalLiftWideBound

/-!
# Chains of all-width pairs below an active terminal roof

A chain indexed by n has n+1 successive all-width edges.
A terminal row extending beyond the reach of its head to an
active roof gives arbitrarily long such chains ending at that
head. Completed chains pass through signed comparisons of
reached intervals.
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


open ImageCoreReachMaxAndMinimalScreen

def WideChain (reg : Reg Ω) : ℕ → Ω → Ω → Prop
  | 0, a, b => Wide reg a b
  | n+1, a, b => ∃ t, WideChain reg n a t ∧ Wide reg t b

variable {reg : Reg Ω}

theorem WideChain.ends (h : WideChain reg n a b) : Wide reg a b := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨t,u,v⟩ := h
    exact (ih u).trans v

theorem Nest.chain (v : Nest reg (n+1) a) (h : p < a) :
    ∃ t, p < t ∧ WideChain reg n t a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨t,_,j,_,u,_⟩ := v {p} (by simpa)
    exact ⟨t,j _ (Finset.mem_singleton_self _),u⟩
  | succ n ih =>
    obtain ⟨t,_,j,_,u,w⟩ := v {p} (by simpa)
    obtain ⟨x,l,m⟩ := ih w (j _ (Finset.mem_singleton_self _))
    exact ⟨x,l,t,m,u⟩

theorem Beyond.nest (v : Beyond reg a b z) (t : Active z) (n : ℕ) : Nest reg n a := by
  let I := {p : Ω // reachMax reg a < p ∧ p < z ∧ Fact [a,b,p] 1}
  have next (p : Ω) (h : p < z) : ∃ q : I, p < q.1 := by
    obtain ⟨q,l,r,_,w⟩ := t.recurring (tests_empty z z) (by simp) v.2.1 (max_lt v.2.2 h)
    exact ⟨⟨q,(max_lt_iff.mp l).1,r,w⟩,(max_lt_iff.mp l).2⟩
  obtain ⟨i,_⟩ := next _ v.2.2
  choose s hs using fun p : I => next p.1 p.2.2.1
  let u (k : ℕ) := s^[k] i
  have strict : StrictMono (fun k => (u k).1) :=
    strictMono_nat_of_lt_succ fun k => by
      have m : u (k+1) = s (u k) := by simp [u,Function.iterate_succ_apply']
      rw [m]
      exact hs _
  exact nest_of_roofs (u:=fun k => (u k).1) (fun i _ =>
    ⟨v.1,(u i).2.2.2,(u i).2.1⟩) (fun _ _ h _ => strict h)

theorem Beyond.chain (v : Beyond reg a b z) (t : Active z) (n : ℕ) (l : p < a) :
    ∃ u, p < u ∧ WideChain reg (n+1) u b := by
  obtain ⟨u,w,k⟩ := (v.nest t (n+1)).chain l
  exact ⟨u,w,a,k,v.wide⟩

theorem Window.chain (w : Window d p e q f g) (u : TraceLe d e) (v : TraceLe e d)
    (dx : d ≤ x) (k : WideChain reg n x y) (m : crest reg y ≤ p) :
    WideChain reg n (f x) (f y) ∧ crest reg (f y) ≤ q := by
  induction n generalizing y with
  | zero => exact w.wide u v dx k m
  | succ n ih =>
    obtain ⟨t,j,l⟩ := k
    obtain ⟨z,_⟩ := ih j (l.le.trans ((lt_crest reg _).le.trans m))
    obtain ⟨a,b⟩ := w.wide u v (dx.trans j.ends.pin.lt.le) l m
    exact ⟨⟨_,z,a⟩,b⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WideChain.ends
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Nest.chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.nest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.chain

