import LogicUnity.CrossRepo.JointPinsCardinalPseudo

/-!
# Extending a partial prescription on the measured well-order

A strictly ordered graph can be interpolated on all inputs if each
marked output is regular and greater than its input. Almost every
point of the measured order is regular in the required sense.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

def RegularCut (y : Ω) : Prop :=
  ∀ x < y, ∀ f : Ω → Ω, (∀ a < x, f a < y) → ∃ z < y, ∀ a < x, f a < z

variable (M)

theorem constant_below (g : Ω → Ω) (h : {a | g a < a} ∈ M.U) :
    ∃ b, {a | g a = b} ∈ M.U := by
  by_contra! n
  have v := M.diag (fun b => {a | g a ≠ b}) (fun b =>
    Ultrafilter.compl_mem_iff_notMem.mpr (n b))
  obtain ⟨a,l,u⟩ := M.U.nonempty_of_mem (M.U.inter_mem h v)
  exact u _ l rfl

theorem regular_cuts : {y | RegularCut y} ∈ M.U := by
  classical
  let A (x y : Ω) := ∀ f : Ω → Ω, (∀ a < x, f a < y) → ∃ z < y, ∀ a < x, f a < z
  refine M.diag (fun x => {y | A x y}) ?_
  intro x
  by_contra l
  have bad := Ultrafilter.compl_mem_iff_notMem.mpr l
  have w (y : Ω) : ∃ f : Ω → Ω, ¬ A x y →
      (∀ a < x, f a < y) ∧ ¬ ∃ z < y, ∀ a < x, f a < z := by
    by_cases t : A x y
    · exact ⟨id,fun n => (n t).elim⟩
    unfold A at t
    simp only [not_forall] at t
    obtain ⟨f,m,n⟩ := t
    exact ⟨f,fun _ => ⟨m,n⟩⟩
  choose f hf using w
  have v (a : Ω) : ∃ b, {y | a < x → f y a = b} ∈ M.U := by
    by_cases t : a < x
    · obtain ⟨b,h⟩ := constant_below M (fun y => f y a)
        (Filter.mem_of_superset bad fun y r => (hf y r).1 a t)
      exact ⟨b,Filter.mem_of_superset h fun _ r _ => r⟩
    exact ⟨x,Filter.mem_of_superset Filter.univ_mem fun _ _ r => (t r).elim⟩
  choose b hb using v
  obtain ⟨z,g,h⟩ := M.above (M.diag (fun a => Set.Ioi (b a)) (fun a => M.tail _)) x
  obtain ⟨y,⟨r,t⟩,k⟩ := M.above (M.U.inter_mem bad (M.diag _ hb)) z
  exact (hf y r).2 ⟨z,k,fun a m => lt_of_eq_of_lt (t a (m.trans (h.trans k)) m)
    (g a (m.trans h))⟩

include M in
theorem interpolate (R : Ω → Ω → Prop)
    (v : ∀ {x y}, R x y → x < y ∧ RegularCut y)
    (u : ∀ {x y a b}, R x y → R a b → x ≤ a → y ≤ b)
    (s : ∀ {x y a b}, R x y → R a b → x < a → y < b) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ x y, R x y → g x = y := by
  classical
  let W : WellFounded ((· < ·) : Ω → Ω → Prop) := wellFounded_lt
  let P (x : Ω) (w : ∀ a, a < x → Ω) := {z | ∀ a, ∀ h : a < x, w a h < z}
  have l (x w) : (P x w).Nonempty := by
    let F (a : Ω) := if h : a < x then Set.Ioi (w a h) else Set.univ
    have m (a : Ω) : F a ∈ M.U := by
      unfold F
      split
      · exact M.tail _
      exact Filter.univ_mem
    obtain ⟨z,t,h⟩ := M.above (M.diag _ m) x
    refine ⟨z,fun a r => ?_⟩
    simpa only [F,dif_pos r,Set.mem_Ioi] using t a (r.trans h)
  let step (x : Ω) (w : ∀ a, a < x → Ω) :=
    if h : ∃ y, R x y then h.choose else W.min (P x w) (l x w)
  let g := W.fix step
  have e (x) : g x = step x (fun a _ => g a) := W.fix_eq step x
  have exact_at (x y) (h : R x y) : g x = y := by
    have p : ∃ y, R x y := ⟨y,h⟩
    rw [e]
    unfold step
    rw [dif_pos p]
    exact le_antisymm (u p.choose_spec h le_rfl) (u h p.choose_spec le_rfl)
  have below (x) : ∀ a b, R a b → x < a → g x < b := by
    induction x using W.induction with
    | h x ih =>
      intro a b t m
      by_cases n : ∃ y, R x y
      · obtain ⟨y,h⟩ := n
        rw [exact_at x y h]
        exact s h t m
      obtain ⟨z,k,q⟩ := (v t).2 x (m.trans (v t).1) g
        (fun d r => ih d r _ _ t (r.trans m))
      rw [e]
      unfold step
      rw [dif_neg n]
      exact lt_of_le_of_lt (le_of_not_gt (W.not_lt_min (P x (fun a _ => g a))
        (show z ∈ P x (fun a _ => g a) from fun i r => q i r))) k
  refine ⟨g,fun a b h => ?_,exact_at⟩
  by_cases n : ∃ y, R b y
  · obtain ⟨y,r⟩ := n
    rw [exact_at b y r]
    exact below a b y r h
  rw [e b]
  unfold step
  rw [dif_neg n]
  exact W.min_mem (P b (fun a _ => g a)) (l _ _) a h

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.regular_cuts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.interpolate
