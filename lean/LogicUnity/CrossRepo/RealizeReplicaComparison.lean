import LogicUnity.CrossRepo.RealizeReplicaGaps

/-!
# A computable comparison across normalization, on the whole limit

The raw term stream gives the maps into the common target. All represented
points can be compared by inspecting their least supports. The criterion
for cofinally many new *names* differs from the criterion for cofinally
many new *points*.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}
open RawNormalizationReduction (CompleteStep Normalizes)
open RawCompletionConfluence (canonical canonical_path canonical_limit)
open RealizeChartSteps (relay)
open FactLogic
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
    {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} {j : E.A} {ks : List ℕ}

theorem above (m : StrictMono f) (y : Y) : ∃ x, y < D.includeOld m x := by
  obtain ⟨z,h⟩ := D.cofinal y
  obtain ⟨x,b⟩ := shift_cofinal U m z
  exact ⟨x,h.trans (D.incl.mono b)⟩

namespace Link
variable (h : Link P Q f T S) (x : AtLimit C j P T) (y : AtLimit C j Q S)
include h

theorem finite (n : ℕ) (z : Stage U (width P) n) :
    y.charts.finite D n (h.change.up U n z) = x.charts.finite D n z :=
  h.change.compare D x.charts y.charts (h.names y) n z

theorem commutes :
    D.includeOld y.mono ∘ shift U f h.change.move = D.includeOld x.mono :=
  (D.factor x.mono y.mono h.change.move).mpr (h.names y)

theorem membership (z : IterUlt U) :
    D.includeOld y.mono z ∈ Set.range (D.includeOld x.mono) ↔ ∀ k ∈ slots z, k ∈ Set.range f := by
  rw [←h.commutes D x y,←range_iff h.change.move]
  exact ⟨by rintro ⟨p,e⟩;exact ⟨p,(D.chart_el y.mono).mono.injective e⟩,
    by rintro ⟨p,rfl⟩;exact ⟨p,rfl⟩⟩

theorem marked (k : ℕ) :
    D.includeOld y.mono (seed k) ∈ Set.range (D.includeOld x.mono) ↔ k ∈ Set.range f := by
  rw [h.membership D x y,slots_seed]
  simp

theorem cofinal_names :
    (∀ z, ∃ k, z < D.includeOld y.mono (seed k) ∧ D.includeOld y.mono (seed k) ∉
      Set.range (D.includeOld x.mono)) ↔ ∀ n, ∃ k > n, k ∉ Set.range f := by
  have m := (D.chart_el y.mono).mono.comp (seed_strictMono U)
  constructor
  · intro a n
    obtain ⟨k,b,c⟩ := a (D.includeOld y.mono (seed n))
    exact ⟨k,m.lt_iff_lt.mp b,fun t => c ((h.marked D x y _).mpr t)⟩
  · intro a z
    obtain ⟨p,e⟩ := above D y.mono z
    obtain ⟨n,b⟩ := seed_cofinal U p
    obtain ⟨k,l,v⟩ := a n
    exact ⟨k,e.trans ((D.chart_el y.mono).mono (b.trans (seed_strictMono U l))),
      fun t => v ((h.marked D x y _).mp t)⟩

theorem cofinal_points :
    (∀ z, ∃ p, z < D.includeOld y.mono p ∧ (slots p).card = 2 ∧
      D.includeOld y.mono p ∉ Set.range (D.includeOld x.mono)) ↔ ∃ i, i ∉ Set.range f := by
  constructor
  · intro a
    obtain ⟨p,_,_,e⟩ := a (D.into (seed 0))
    by_contra! l
    exact e ((h.membership D x y _).mpr fun i _ => l i)
  · rintro ⟨i,e⟩ z
    obtain ⟨p,b⟩ := above D y.mono z
    obtain ⟨q,l,m,r⟩ := above_with U i p
    exact ⟨q,b.trans ((D.chart_el y.mono).mono l),r,fun t => e ((h.membership D x y q).mp t i m)⟩

end Link

namespace Allowed
variable (h : Allowed P ks) (x : AtLimit C j P T)
include h

theorem tests (z : IterUlt U) :
    D.includeOld (h.limit x).1.mono z ∈ Set.range (D.includeOld x.mono) ↔
      ∀ k ∈ slots z, accepts P ks k = true := by
  simp only [h.accepts_iff x.ok.valid x.lim]
  exact (h.limit x).2.membership D x (h.limit x).1 z

theorem names_iff :
    let y := (h.limit x).1
    (∀ z, ∃ k, z < D.includeOld y.mono (seed k) ∧ D.includeOld y.mono (seed k) ∉
      Set.range (D.includeOld x.mono)) ↔ period P < period (result P ks) :=
  ((h.limit x).2.cofinal_names D x (h.limit x).1).trans (h.extension x.ok.valid x.lim).bands.gaps

theorem points_iff :
    let y := (h.limit x).1
    (∀ z, ∃ p, z < D.includeOld y.mono p ∧ (slots p).card = 2 ∧
      D.includeOld y.mono p ∉ Set.range (D.includeOld x.mono)) ↔ P.length < (result P ks).length :=
  ((h.limit x).2.cofinal_points D x (h.limit x).1).trans (h.extension x.ok.valid x.lim).loss

end Allowed

end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.finite
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.commutes
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.membership
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.marked
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.cofinal_names
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.cofinal_points
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.tests
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.names_iff
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.points_iff
