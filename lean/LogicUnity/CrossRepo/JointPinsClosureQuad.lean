import LogicUnity.CrossRepo.JointPinsClosureReturn

/-!
# A motion immediately above a least top

A test for the least top forces it to be fixed since there
is no intermediate point. Consequently the motion admits an
extra proper pin there. At that very roof there are infinitely
many distinct outputs below the original output, and chains
of every finite length starting at the original output.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg



def quad (v p t a : Ω) : ℕ → Ω := cons v (cons p (cons t (fun _ => a)))

omit [WellFoundedLT Ω] in
theorem quad_inc (l : d < p) (u : p < t) (g : t < a) :
    ∀ i j, i < j → j ≤ 3 → quad d p t a i < quad d p t a j := by
  intro i j v h
  interval_cases j <;> interval_cases i <;> simp only [quad,cons] <;>
    first | exact l | exact u | exact g | exact l.trans u | exact u.trans g |
      exact l.trans (u.trans g)

theorem level_pin (M : Motion (o) a p q) (L : Level t) (w : t ⋖ a) (u : q < t) :
    E 3 (quad (o) p t a) (quad (o) q t a) := by
  classical
  refine unfold_E.mpr ⟨⟨quad_inc M.lo (M.1.trans u) w.lt,
    quad_inc (M.lo.trans M.1) u w.lt,?_⟩,?_⟩
  · intro i j
    interval_cases i
    exacts [le_rfl,M.1.le,le_rfl,le_rfl]
  intro F low
  obtain ⟨A,h,k,J⟩ := Level.test L (z:=(o)) a
  have s : A ⊆ A ∪ F := Finset.subset_union_left
  have v : F ⊆ A ∪ F := Finset.subset_union_right
  obtain ⟨f,H,Z,Q⟩ := M.copy hreg (F:=A ∪ F) (by
    intro z m
    rcases Finset.mem_union.mp m with i|i
    exacts [(k _ i).trans_lt w.lt,low _ i])
  have T := le_antisymm (w.le_of_lt (H.bound _ (s h))) (J _ s _ H)
  have G := H.restrict v
  refine ⟨f,G.mono,G.fix,?_,G.bound,G.keep⟩
  intro i j y
  interval_cases i
  exacts [Z,Q,T,(lt_irrefl a (low _ y)).elim]

theorem level_chains (M : Motion (o) a p q) (L : Level t) (w : t ⋖ a) (u : q < t) :
    Set.Infinite {r | Motion (o) t r p} ∧ ∀ n, Chain (o) t n p := by
  classical
  have W := level_pin hreg M L w u
  refine ⟨infinite_outputs hreg W (i:=1) (s:=2) (by decide) (by decide) M.1,?_⟩
  intro n
  induction n with
  | zero => exact .base (M.1.trans u)
  | succ n ih =>
    have m := drop_last M w u
    have C0 : Chain (o) t (n+1) q := .step m ih
    obtain ⟨A,j,k,H⟩ := C0.remember (M.lo.trans (M.1.trans u))
    let F := insert (o) (insert t A)
    have B : A ⊆ F := fun _ m => by simp [F,m]
    obtain ⟨f,G⟩ := W.respond F (by
      intro z s
      simp only [F,Finset.mem_insert] at s
      rcases s with rfl|rfl|s
      exacts [(M.lo.trans M.1).trans M.hi,w.lt,(k _ s).trans_lt w.lt])
    have T : f t = t := G.pin 2 (by decide) (by simp [quad,cons,F])
    have Q : f q = p := G.pin 1 (by decide) (B j)
    have Z : f (o) = (o) := G.pin 0 (by decide) (by simp [quad,cons,F])
    have V : PosCopy a (o) F f := ⟨G.mono,G.fix,G.bound,G.keep⟩
    have R := H _ _ f (V.restrict B)
    rwa [Z,T,Q] at R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.level_pin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.level_chains
