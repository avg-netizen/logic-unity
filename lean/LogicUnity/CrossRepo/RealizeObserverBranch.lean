import LogicUnity.CrossRepo.RealizeObserverWalks

/-!
# The idempotent witnesses on a limit branch

At each index a name already occurs on every sufficiently long
literal child. The genuine reply is obtained by acting on the
selected names. Each reply is new even at the level of profiles.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

open RealizeQiProcess (rowCode inputs)
open RawCallOrder AppSemanticCompletion ReflectionCompletion CompletionLos
open RealizeBranches (AtLimit pointCode actionCode Live ins row)
variable {G Q : Pat} {T : Deck} {θ : ℕ → Ultrafilter Stack} (u : SystemOfNames θ)

local notation "K" => D.onComposition E C

variable (h : AtLimit C j G T)
local notation "X" => D.includeOld h.mono ∘ seed (M:=U)
local notation "π" => tag H θ ∘ pointCode G T


include h in
theorem child_labels (n k : ℕ) (b : k ≤ RealizeBranches.width G n + 1) :
    (π) k = label H θ (branch G T n) k := by
  rw [Function.comp_apply,h.point n k b];rfl

include D u h L

theorem at_branch (i : ℕ) : Names D j ((π) i) ((X) i) := by
  rw [Function.comp_apply,Function.comp_apply,D.axis]
  exact tagged D j L H u (pointCode G T i)

theorem branch_order {i k : ℕ} : Before ((π) i) ((π) k) ↔ i < k := by
  rw [(at_branch D j L H u h i).before (at_branch D j L H u h k)]
  exact ((D.chart_el h.mono).mono.comp (seed_strictMono U)).lt_iff_lt

theorem branch_row (i : ℕ) :
    RowTest (actionCode G T i) ((row G i).1.map (π)) (row G i).2 := by
  rw [row_iff L (at_branch D j L H u h)]
  have e := RealizeBranches.long h.ok.valid h.lim i
  rw [h.row_map D i i e,RealizeBranches.row_eq h.ok.valid h.lim i i e]
  exact D.acts E C j (D.promote E C j (h.finite i)) e

omit D h L in
theorem labelled_reply (inputs : List ℕ) (f : ℕ → Code) (c : Code) :
    List.Forall₂ Same ((inputs.map (tag H θ ∘ f)).map (liftList c))
      (((inputs.map f).map (Code.app c)).map (tag H θ)) := by
  induction inputs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (lift_tag H u _ _) ih

theorem images (i : ℕ) (xs : List ℕ) :
    List.Forall₂ (Names D j) ((xs.map (π)).map (liftList (actionCode G T i)))
      ((xs.map (X)).map (D.onMap E (W (actionCode G T i)))) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ((at_branch D j L H u h _).image L _) ih

theorem reply_new (r : Live G i) {k} (b : k ∈ ins G i) :
    ∀ m, ¬Same (liftList (actionCode G T i) ((π) k)) ((π) m) := by
  intro m e
  have eq := (((at_branch D j L H u h k).image L _).same (at_branch D j L H u h m)).mp e
  have q := (h.actual D r).2.2.2
  exact q _ (List.mem_map_of_mem (List.mem_map_of_mem b)) ⟨s m,eq.symm⟩

theorem branch_answer (r : Live G i) :
    let us := (ins G i).map (X)
    let ys := ((ins G i).map (π)).map (liftList (actionCode G T i))
    let f := D.onMap E (W (actionCode G T i))
    ReqAt ((row G i).1.map (X)) (row G i).2 us ∧
    Answered f ((X) (i+2)) ((row G i).1.map (X)) (row G i).2 us ∧
    List.Forall₂ (Names D j) ys (us.map f) ∧
    List.Forall₂ Same ys ((RealizeBranches.reply G T i).map (tag H θ)) ∧
    ∀ P ∈ ys, ∀ m, ¬Same P ((π) m) := by
  obtain ⟨q,t,_,_⟩ := h.actual D r
  refine ⟨q,t,images D j L H u h _ _,labelled_reply H u _ _ _,?_⟩
  intro P p
  obtain ⟨_,b,rfl⟩ := List.mem_map.mp p
  obtain ⟨k,g,rfl⟩ := List.mem_map.mp b
  exact reply_new D j L H u h r g

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.child_labels
#print axioms LogicUnity.CrossRepo.RealizeObservers.at_branch
#print axioms LogicUnity.CrossRepo.RealizeObservers.branch_order
#print axioms LogicUnity.CrossRepo.RealizeObservers.branch_row
#print axioms LogicUnity.CrossRepo.RealizeObservers.images
#print axioms LogicUnity.CrossRepo.RealizeObservers.reply_new
#print axioms LogicUnity.CrossRepo.RealizeObservers.branch_answer
