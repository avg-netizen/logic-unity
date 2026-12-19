import LogicUnity.CrossRepo.RealizeBranchLimit

/-!
# Elementary comparison read from finite charts

The finite chart maps into the target may change above their own roofs.
Their restrictions form a compatible family. Its unique factor is the
map along the diagonal stream, with exactly the union of their ranges.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic
open MixedIter (uniform Power prefixIso prefix_seed prefix_elementary liftIndex
  lift_comp lift_seed lift_range emb_el)

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {P Q : Pat} {T : Deck}

local notation "s" => seed (M:=U)
variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} {j : E.A}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

structure Charts (f p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) : Prop where
  sizes : StrictMono f
  each : ∀ n, StrictMono (q n)
  agrees : ∀ n i, i ≤ f n + 1 → p i = q n i

namespace Charts
variable {f p : ℕ → ℕ} {q : ℕ → ℕ → ℕ} (a : Charts f p q)

theorem mono (a : Charts f p q) : StrictMono p := by
  intro i k e
  have l : k ≤ f k := a.sizes.le_apply
  rw [a.agrees k i (by omega),a.agrees k k (by omega)]
  exact a.each k e

noncomputable def finite (a : Charts f p q) (n : ℕ) :=
  D.includeOld (a.each n) ∘ leg U f n

theorem elementary (n : ℕ) : Elementary (a.finite D n) :=
  (D.chart_el (a.each n)).comp (leg_el U f n)

theorem through (n : ℕ) {x : IterUlt U} (e : x < s (f n + 2)) :
    D.includeOld a.mono x = D.includeOld (a.each n) x :=
  (D.agree _ _ _).mpr fun i hi => a.agrees n i (Nat.le_of_lt_succ ((slots_below _ _).mp e _ hi))

theorem triangle (n : ℕ) (x : Stage U f n) :
    D.includeOld a.mono (leg U f n x) = a.finite D n x :=
  a.through D n ((leg_range U _ _ _).mp ⟨x,rfl⟩)

theorem commutes : Compatible (fun n => bond U a.sizes n) (a.finite D) := by
  intro n x
  rw [←a.triangle,←a.triangle]
  exact congrArg (D.includeOld a.mono) (compatible U a.sizes n x)

theorem unique (G : IterUlt U → Y) :
    (∀ n x, G (leg U f n x) = a.finite D n x) ↔ G = D.includeOld a.mono := by
  constructor
  · intro h
    funext z
    obtain ⟨n,x,rfl⟩ := full U a.sizes z
    exact (h n x).trans (a.triangle D n x).symm
  · rintro rfl
    exact a.triangle D

theorem union_range :
    Set.range (D.includeOld a.mono) = ⋃ n, Set.range (a.finite D n) := by
  ext y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,t,rfl⟩ := full U a.sizes x
    exact ⟨n,t,(a.triangle D n t).symm⟩
  · rintro ⟨n,t,rfl⟩
    exact ⟨_,a.triangle D n t⟩

theorem eventual (x : IterUlt U) :
    ∃ k, ∀ n ≥ k, D.includeOld (a.each n) x = D.includeOld a.mono x := by
  obtain ⟨k,e⟩ := seed_cofinal U x
  refine ⟨k,fun n b => (a.through D n (e.trans (seed_strictMono U ?_))).symm⟩
  have u : n ≤ f n := a.sizes.le_apply
  omega

theorem finite_cover (F : Finset Y) (e : ∀ y ∈ F, y ∈ Set.range (D.includeOld a.mono)) :
    ∃ n, ∀ y ∈ F, y ∈ Set.range (a.finite D n) := by
  classical
  rw [a.union_range D] at e
  simp only [Set.mem_iUnion] at e
  choose! k h using e
  obtain ⟨n,l⟩ := (a.commutes D).directed.finset_le (F.image k)
  exact ⟨n,fun y hy => l (k y) (Finset.mem_image_of_mem k hy) (h y hy)⟩

end Charts

namespace AtLimit

theorem charts (h : AtLimit C j P T) : Charts (width P) (named C j P T)
    (fun n => (interpret C j (branch P T n)).1) :=
  ⟨grows h.ok.valid h.lim,fun n => (h.finite n).mono,h.agree⟩

theorem tail (h : AtLimit C j P T) (i : ℕ) :
    Charts (fun n => width P (i+n)) (named C j P T)
      (fun n => (interpret C j (branch P T (i+n))).1) :=
  ⟨fun _ _ a => h.charts.sizes (Nat.add_lt_add_left a i),fun n => h.charts.each (i+n),fun n => h.agree (i+n)⟩

theorem through (h : AtLimit C j P T) (n : ℕ) (x : Stage U (width P) n) :
    D.includeOld h.mono (leg U (width P) n x) =
      D.includeOld (h.finite n).mono (leg U (width P) n x) :=
  h.charts.triangle D n x

theorem all_stages (h : AtLimit C j P T) :
    Set.range (D.includeOld h.mono) = ⋃ n, Set.range
      (D.includeOld (h.finite n).mono ∘ leg U (width P) n) :=
  h.charts.union_range D

end AtLimit

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.Charts.commutes
#print axioms LogicUnity.CrossRepo.RealizeBranches.Charts.unique
#print axioms LogicUnity.CrossRepo.RealizeBranches.Charts.union_range
#print axioms LogicUnity.CrossRepo.RealizeBranches.Charts.eventual
#print axioms LogicUnity.CrossRepo.RealizeBranches.Charts.finite_cover
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.charts
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.tail
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.through
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.all_stages
