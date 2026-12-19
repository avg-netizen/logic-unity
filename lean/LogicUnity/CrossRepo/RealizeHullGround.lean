import LogicUnity.CrossRepo.RealizeHullCompiler
import LogicUnity.CrossRepo.RealizeMixedClosed

/-!
# Minimality without a slot assumption on the competitor

Use the ground functions of the represented iteration. The competitors
can be arbitrary subsets closed under those operations and the indicated
moves. They need not be named copies, elementary, or cofinal.
-/

namespace LogicUnity.CrossRepo.RealizeHull

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic LaverDoughertyJech

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
    (E : EmbeddingAlgebra.{0,w} ℕ) (j : E.A) {p : ℕ → ℕ}

local notation "s" => seed (M:=U)

open MixedIter (Power uniform prefixIso prefix_seed prefix_shift liftIndex
  Commutes GroundClosed operation emb_unary)

variable {J : Type} [LinearOrder J] {T : J → NormalMeasure Ω} (e : Y ≃o MixedIter.Ult T)

def Ground (V : Set Y) := GroundClosed T (e.symm ⁻¹' V)

def Reads := Commutes (uniform U ℕ) T (e ∘ D.into ∘ (prefixIso U).symm)

variable {e D}

theorem through (h : Reads D e) (m : StrictMono p) :
    Commutes (uniform U ℕ) T (e ∘ D.includeOld m ∘ (prefixIso U).symm) := by
  let S := uniform U ℕ
  let g := liftIndex U (OrderEmbedding.ofStrictMono p m)
  have b : Commutes S S g := emb_unary S S m (fun _ => rfl)
  have c : e ∘ D.includeOld m ∘ (prefixIso U).symm =
      (e ∘ D.into ∘ (prefixIso U).symm) ∘ g := by
    funext x
    have a := prefix_shift U p m ((prefixIso U).symm x)
    rw [OrderIso.apply_symm_apply] at a
    change e (D.into _) = e (D.into ((prefixIso U).symm (g x)))
    rw [show g x = _ from a.symm,OrderIso.symm_apply_apply]
  rw [c]
  intro f x
  exact (congrArg (e ∘ D.into ∘ (prefixIso U).symm) (b f x)).trans (h f (g x))

theorem ground_chart (h : Reads D e) (m : StrictMono p) :
    Ground e (Set.range (D.includeOld m)) := by
  let F := e ∘ D.includeOld m ∘ (prefixIso U).symm
  have b : e.symm ⁻¹' Set.range (D.includeOld m) = Set.range F := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨prefixIso U x,by simp [F,hx]⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,(e.symm_apply_apply _).symm⟩
  unfold Ground
  rw [b]
  intro K _ f x w
  choose y r using w
  rw [show x = F ∘ y from (funext r).symm]
  exact ⟨_,(through h m).operation_eq f y⟩

theorem generated (h : Reads D e) {V : Set Y} (a : Ground e V)
    (m : StrictMono p) (c : ∀ i, D.includeOld m (s i) ∈ V) :
    Set.range (D.includeOld m) ⊆ V := by
  let F := e ∘ D.includeOld m ∘ (prefixIso U).symm
  have l : GroundClosed (uniform U ℕ) (F ⁻¹' (e.symm ⁻¹' V)) := by
    intro K _ f y w
    change F (operation _ f y) ∈ e.symm ⁻¹' V
    rw [show F (operation _ f y) = _ from (through h m).operation_eq f y]
    exact a f _ w
  rintro _ ⟨x,rfl⟩
  have w : prefixIso U x ∈ F ⁻¹' (e.symm ⁻¹' V) := by
    apply (l.membership _).mpr
    intro i _
    rw [←prefix_seed]
    simpa only [F,Set.mem_preimage,Function.comp_apply,OrderIso.symm_apply_apply] using c i
  simpa only [F,Set.mem_preimage,Function.comp_apply,OrderIso.symm_apply_apply] using w

theorem minimal (h : Reads D e) :
    IsLeast {V | Ground e V ∧ Closed D E j V} (Set.range (base D E j)) :=
  ⟨⟨ground_chart h _,closed D E j⟩,fun _ a =>
    generated h a.1 (strict E j) (marked D E j a.2)⟩

variable {E} {C : ComposeLaws E} (j : E.A) (L : Laver E C)

include L in
theorem minimal_program (h : Reads D e) :
    IsLeast {V | Ground e V ∧ Program D C j V} (Set.range (base D E j)) :=
  ⟨⟨ground_chart h _,program D j L⟩,fun _ a =>
    (minimal E j h).2 ⟨a.1,code_closed D j a.2⟩⟩

theorem reads_iterate (U : NormalMeasure Ω) : Reads (iterate U) (prefixIso U) := by
  intro f x
  simp only [Function.comp_apply,iterate,id_eq,OrderIso.apply_symm_apply]

open MixedIter (firstRoll First)
open RealizeFirstAction (roll_bridge axis)

theorem reads_collapse {A : Type} [LinearOrder A] [WellFoundedLT A] (M : NormalMeasure A) :
    Reads (collapse M) (firstRoll M) := by
  have b : firstRoll M ∘ (collapse M).into ∘ (prefixIso M).symm = liftIndex M (axis M) := by
    funext x
    change firstRoll M (RealizeFirstAction.bridge M ((prefixIso M).symm x)) = _
    rw [roll_bridge,OrderIso.apply_symm_apply]
  unfold Reads
  rw [b]
  exact emb_unary (uniform M ℕ) (uniform M (First M)) (axis M).strictMono (fun _ => rfl)

end LogicUnity.CrossRepo.RealizeHull

#print axioms LogicUnity.CrossRepo.RealizeHull.through
#print axioms LogicUnity.CrossRepo.RealizeHull.ground_chart
#print axioms LogicUnity.CrossRepo.RealizeHull.generated
#print axioms LogicUnity.CrossRepo.RealizeHull.minimal
#print axioms LogicUnity.CrossRepo.RealizeHull.minimal_program
#print axioms LogicUnity.CrossRepo.RealizeHull.reads_iterate
#print axioms LogicUnity.CrossRepo.RealizeHull.reads_collapse
