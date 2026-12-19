import LogicUnity.CrossRepo.ImageCoreReachIntervals
import LogicUnity.CrossRepo.ImageCorePositiveLimit

/-!
# One bounded group of heads and its terminal types

At a cut that no smaller point reaches, a finite set of low
parameters has a common strict bound on every proper position
of every nontrivial fact with one of those heads. Above it, the
terminal type over this set is constant along reach intervals.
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


def Stopped (a : Ω) := ∀ p < a, ¬Reach p a

def Screen (F : Finset Ω) (b : Ω) :=
  ∀ p ∈ F, p ≤ b ∧ ∀ c, b < c → ¬ Reach p c

def TerminalType (F : Finset Ω) (t : Ω) (xs : List Ω) (l : ℕ) :=
  (∀ x ∈ xs, x ∈ F) ∧ Fact (xs ++ [t]) l

theorem stop_bound (v : p < a) (u : ¬Reach p a) :
    ∃ b < a, p ≤ b ∧ ∀ c, b < c → ¬ Reach p c := by
  classical
  have k : ¬ Local p p a := fun s => u ⟨v.le,s⟩
  unfold Local at k
  push Not at k
  obtain ⟨G,w,h⟩ := k
  let H := insert p G
  have n : H.Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  have t : ∀ x ∈ H, x < a := by
    intro x r
    exact (Finset.mem_insert.mp r).elim (fun y => y.trans_lt v) (w x)
  refine ⟨_,t _ (H.max'_mem n),Finset.le_max' H p (Finset.mem_insert_self p G),?_⟩
  intro c d e
  obtain ⟨f,g,r⟩ := e.2 G (fun x i =>
    (Finset.le_max' H x (Finset.mem_insert_of_mem i)).trans_lt d)
  obtain ⟨x,i,j⟩ := h _ g
  exact (r _ i).not_ge j

theorem Stopped.screen (h : Stopped a) (b : p < a) (u : ∀ y ∈ F, y < a) :
    ∃ q < a, p ≤ q ∧ Screen F q := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨p,b,le_rfl,by simp [Screen]⟩
  | @insert y F _ ih =>
    have w := u y (Finset.mem_insert_self _ _)
    obtain ⟨t,s,j,z⟩ := stop_bound w (h _ w)
    obtain ⟨r,k,e,v⟩ := ih (fun _ i => u _ (Finset.mem_insert_of_mem i))
    refine ⟨max t r,max_lt s k,e.trans (le_max_right ..),?_⟩
    intro x i
    rcases Finset.mem_insert.mp i with rfl|g
    · exact ⟨j.trans (le_max_left ..),fun c d => z _ ((le_max_left ..).trans_lt d)⟩
    exact ⟨(v _ g).1.trans (le_max_right ..),fun _ d =>
      (v _ g).2 _ ((le_max_right ..).trans_lt d)⟩

theorem Screen.above (h : Screen F b) (v : b < c) (m : ∀ x ∈ xs, x ∈ F) :
    ∀ x ∈ xs, x < c := fun _ i => (h _ (m _ i)).1.trans_lt v

theorem Screen.proper (h : Screen F b) (t : Fact zs l) (v : l+2 ≤ zs.length)
    (m : zs[0]'(by omega) ∈ F) : ∀ x ∈ zs.dropLast, x ≤ b :=
  fun x y => le_of_not_gt fun q => (h _ m).2 x q (reach_member t v y)

theorem Screen.interval (h : Screen F b) (v : b < a) (k : Reach a c) :
    TerminalType F c = TerminalType F a := by
  funext xs l
  apply propext
  apply and_congr_right
  intro s
  cases xs with
  | nil =>
    have f (z : Ω) : ¬ Fact ([] ++ [z]) l := by
      intro t
      have := (fact_shape t).2
      simp at this
      omega
    exact iff_of_false (f _) (f _)
  | cons y w =>
    have j := h y (s _ List.mem_cons_self)
    exact k.interval k.1 le_rfl (safe_of_stop (j.1.trans v.le) (j.2 a v))
      rfl (h.above v s)

theorem Screen.same (h : Screen F b) (v : b < a) (t : Fact zs l) (w : l+2 ≤ zs.length)
    (head : zs[0]'(by omega) = a) (m : q ∈ zs.dropLast) :
    TerminalType F q = TerminalType F a := by
  have k := reach_member t (by omega) m
  rw [head] at k
  exact h.interval v k

include reg in
theorem Blocks.stopped (h : Blocks a) : Stopped a := by
  intro p t w
  obtain ⟨r,c,b,l,v⟩ := h p t
  obtain ⟨G,e,d⟩ := inside_failure reg c l
  obtain ⟨f,m,j⟩ := w.2 G (fun _ s => (e _ s).trans_le v)
  obtain ⟨y,u,x⟩ := d _ (posCopy_mono_param b m)
  exact (j _ u).not_ge x


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.stop_bound
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Stopped.screen
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.above
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.proper
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.interval
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.same
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.stopped
