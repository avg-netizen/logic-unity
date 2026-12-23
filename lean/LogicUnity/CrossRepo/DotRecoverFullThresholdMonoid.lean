import LogicUnity.CrossRepo.DotRecoverFullOreAge
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Lattice.Fold
namespace LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid
open Function DotRecoverFullOreAge
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- The unbounded weak inverse threshold of an expansive
monotone map; this is the operation used by Jech's Ω, with
composition by the chosen forward code. -/
noncomputable def ceiling (f : α→α) (H : ∀ x,x≤f x) (t : α) : α :=
  WellFounded.min wellFounded_lt {x | t≤f x} ⟨t,H t⟩

theorem ceiling_ge (f : α→α) (H : ∀ x,x≤f x) (t : α) : t≤f (ceiling f H t) :=
  WellFounded.min_mem wellFounded_lt {x | t≤f x} _

theorem ceiling_iff (f : α→α) (H : ∀ x,x≤f x) (F : Monotone f) (t x : α) :
    ceiling f H t≤x↔t≤f x :=
  ⟨fun L=>(ceiling_ge f H t).trans (F L),
    fun L=>le_of_not_gt (fun N=>WellFounded.not_lt_min wellFounded_lt {p | t≤f p} L N)⟩

theorem ceiling_mono (f : α→α) (H : ∀ x,x≤f x) (F : Monotone f) :
    Monotone (ceiling f H) :=
  fun a b L=>(ceiling_iff f H F _ _).mpr (L.trans (ceiling_ge f H b))

/-- Galois adjunction proves the exact composition rule for
thresholds, without any continuity assumption. -/
theorem ceiling_comp (f g : α→α) (F : Monotone f) (G : Monotone g)
    (HF : ∀ x,x≤f x) (HG : ∀ x,x≤g x) (t : α) :
    ceiling f HF (ceiling g HG t)=
      ceiling (g∘f) (fun x=>(HF x).trans (HG (f x))) t := by
  have E (x : α) : ceiling f HF (ceiling g HG t)≤x ↔
      ceiling (g∘f) (fun x=>(HF x).trans (HG (f x))) t≤x := by
    rw [ceiling_iff f HF F,ceiling_iff g HG G,
      ceiling_iff (g∘f) (fun x=>(HF x).trans (HG (f x))) (G.comp F)]
    rfl
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)

variable {K : Type*} (A : Action K α)

noncomputable def pull (a b : K) : α→α :=
  fun x=>ceiling (A.act a) (fun _=>(A.strict a).le_apply) (A.act b x)

theorem pull_iff (a b : K) (x y : α) :
    pull A a b x≤y↔A.act b x≤A.act a y :=
  ceiling_iff _ _ (A.strict a).monotone _ _

theorem pull_mono (a b : K) : Monotone (pull A a b) :=
  (ceiling_mono _ _ (A.strict a).monotone).comp (A.strict b).monotone

/-- The actual elementary threshold transport is exactly
Jech's Lemma 1.2 for weak preimages. We state it as the explicit
interface of this algebraic normalization theorem. -/
def TransportsThreshold : Prop :=
  ∀ a b t,A.act a (ceiling (A.act b) (fun _=>(A.strict b).le_apply) t)=
    ceiling (A.act (A.app a b)) (fun _=>(A.strict (A.app a b)).le_apply) (A.act a t)

/-- Composition of ANY two weak pull programs collapses to a
single pair of compiler words. It uses threshold transport,
rather than assuming that arbitrary inverse maps commute. -/
theorem pull_comp (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (T : TransportsThreshold A) (a b c d : K) :
    pull A a b ∘ pull A c d = pull A (comp (A.app b c) a) (comp b d) := by
  funext x
  unfold pull
  rw [Function.comp_apply,T b c,
    ceiling_comp _ _ (A.strict a).monotone (A.strict (A.app b c)).monotone]
  have E : A.act (comp (A.app b c) a)=A.act (A.app b c)∘A.act a := funext (C _ _)
  have F : A.act (comp b d) x=A.act b (A.act d x) := C b d x
  apply le_antisymm
  · apply (ceiling_iff _ _ ((A.strict (A.app b c)).monotone.comp (A.strict a).monotone) _ _).mpr
    rw [←F,←E]
    exact ceiling_ge _ _ _
  · apply (ceiling_iff _ _ (A.strict (comp (A.app b c) a)).monotone _ _).mpr
    rw [F,E]
    exact ceiling_ge _ _ _

/-- A simultaneous family of weak scalar lower bounds is
prefixed precisely when all corresponding one-variable code
comparisons hold. -/
theorem prefixed_pulls {ι : Type*} (s : Finset ι) (a b : ι→K) (x : α)
    [OrderBot α] :
    s.sup (fun i=>pull A (a i) (b i) x)≤x ↔
      ∀ i∈s,A.act (b i) x≤A.act (a i) x := by
  rw [Finset.sup_le_iff]
  exact forall_congr' (fun i=>imp_congr_right (fun _=>pull_iff A _ _ _ _))

#print axioms ceiling_iff
#print axioms ceiling_comp
#print axioms pull_comp
#print axioms prefixed_pulls
end LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid
