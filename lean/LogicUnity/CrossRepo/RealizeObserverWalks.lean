import LogicUnity.CrossRepo.RealizeObserverRaw

/-!
# Names along the literal call tree

The index-to-name choices are arbitrary. Every inherited actor
operates on these names and the same actor supplies the actual
completion answers in the target model.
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


def tag (θ : ℕ → Ultrafilter Stack) (c : Code) := θ (index H c)

def label (θ : ℕ → Ultrafilter Stack) (T : Deck) := tag H θ ∘ T.1

include u in
theorem lift_tag (c a : Code) :
    Same (liftList c (tag H θ a)) (tag H θ (.app c a)) := by
  rw [Same,lift_profile,tag,tag,(u _).2,(u _).2,edge_image H]
  have f := RealizeQiLeast.image_eq H c (index H a)
  have e : (initial H).act (build H c) (index H a) = index H (.app c a) := by
    rw [←computes_initial H a,←computes_initial H,build,eval]
    exact ((initial H).crit_app _ _).symm
  rw [←f,e]

include L u

theorem tagged (c : Code) :
    Names D j (tag H θ c) (D.onCut E (W c)) := by
  rw [cut_mark D j L H]
  exact names_mark D j (u _)

theorem labelled (T : Deck) (i : ℕ) :
    Names D j (label H θ T i) ((interpret K j T).1 i) := by
  rw [D.chart]
  exact tagged D j L H u _

theorem on_row (r : Realized K j G T) (e : i < G.length) :
    RowTest (rowCode T i) (G[i].1.map (label H θ T)) G[i].2 := by
  rw [row_iff L (labelled D j L H u T)]
  exact D.acts E C j r e

theorem holds (r : Realized K j G T) : Holds G (label H θ T) := by
  refine ⟨r.valid,fun i => proper_iff.mpr (labelled D j L H u T i).finite,?_,?_⟩
  · rw [namesOf,List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {i k} t =>
      ((labelled D j L H u T i).before (labelled D j L H u T k)).mpr (r.mono t)
  intro w m
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨_,on_row D j L H u r h⟩

theorem every_walk (v : Valid G) {ms : List ℕ} (p : walk rawStep G ms = some Q) :
    let T := trace G (source G) ms
    let f := (interpret K j T).1
    Holds Q (label H θ T) ∧
    ReflectionCertificates.Cert (imageSystem Y).toSys Q f ∧
    ∀ (i : ℕ) (e : i < Q.length),
      RowTest (rowCode T i) (Q[i].1.map (label H θ T)) Q[i].2 ∧
      (suitable Q[i].1 = true → ∀ us, ReqAt (Q[i].1.map f) Q[i].2 us →
        Answered (D.onMap E (W (rowCode T i))) (f (i+2)) (Q[i].1.map f) Q[i].2 us) := by
  obtain ⟨r,h,q⟩ := D.any_walk E C j v p
  exact ⟨holds D j L H u r,h,fun i e => ⟨on_row D j L H u r e,q i e⟩⟩

theorem answer_names (r : Realized K j G T) (e : i < G.length)
    (fit : suitable G[i].1 = true) {us : List ℕ}
    (q : ReqAt (G[i].1.map (interpret K j T).1) G[i].2 (us.map (interpret K j T).1)) :
    let f := D.onMap E (W (rowCode T i))
    let a := (interpret K j T).1
    Answered f (a (i+2)) (G[i].1.map a) G[i].2 (us.map a) ∧
    List.Forall₂ (Names D j) ((us.map (label H θ T)).map (liftList (rowCode T i)))
      ((us.map a).map f) := by
  refine ⟨D.respond E C j r e fit q,?_⟩
  clear q
  induction us with
  | nil => exact .nil
  | cons k _ ih => exact .cons ((labelled D j L H u T k).image L _) ih

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.lift_tag
#print axioms LogicUnity.CrossRepo.RealizeObservers.tagged
#print axioms LogicUnity.CrossRepo.RealizeObservers.labelled
#print axioms LogicUnity.CrossRepo.RealizeObservers.on_row
#print axioms LogicUnity.CrossRepo.RealizeObservers.holds
#print axioms LogicUnity.CrossRepo.RealizeObservers.every_walk
#print axioms LogicUnity.CrossRepo.RealizeObservers.answer_names
