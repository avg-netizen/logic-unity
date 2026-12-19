import LogicUnity.CrossRepo.RealizeOrbitRows
import LogicUnity.CrossRepo.RealizePairAlgebra

/-! # Which compiled actions preserve an old point? -/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]


local notation "s" => seed (M:=U)
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource RealizeOrbitRows
universe w
namespace Representation
variable (D : Representation U Y) (E : EmbeddingAlgebra.{0,w} ℕ)
  (C : ComposeLaws E) (j : E.A)

theorem domain (b : E.A) (x : IterUlt U) :
    D.onMap E b (D.observe E j x) ∈ Set.range (D.observe E j) ↔
    ∀ i ∈ slots x, Hit E j b i :=
  D.old_domain _ _ _

theorem seed_domain (b : E.A) (i : ℕ) :
    D.onMap E b (D.observe E j (s i)) ∈ Set.range (D.observe E j) ↔ Hit E j b i := by
  rw [D.domain]
  simp [slots,MixedIter.prefix_seed,MixedIter.support_seed]

theorem source_domain {xs : Row} {l : ℕ} (ord : xs.Pairwise (· < ·)) (pos : 0 < l) (x : IterUlt U) :
    D.onMap E (eval C j (compile (xs,l))) (D.observe E j x) ∈ Set.range (D.observe E j) ↔
    ∀ i ∈ slots x, ¬Hole xs i := by
  rw [D.domain]
  simp only [compiled_iff C j ord pos]

theorem source_seed {xs : Row} {l : ℕ} (ord : xs.Pairwise (· < ·)) (pos : 0 < l) (i : ℕ) :
    D.onMap E (eval C j (compile (xs,l))) (D.observe E j (s i)) ∉ Set.range (D.observe E j) ↔
    missing xs i = true := by
  rw [D.seed_domain,compiled_iff C j ord pos,not_not,missing_iff]

theorem source_total {xs : Row} {l : ℕ} (ord : xs.Pairwise (· < ·)) (pos : 0 < l) :
    (∀ x, D.onMap E (eval C j (compile (xs,l))) (D.observe E j x) ∈ Set.range (D.observe E j)) ↔
    Set.OrdConnected {n | n ∈ xs} := by
  constructor
  · intro h
    constructor
    intro a ha b hb i mem
    by_contra z
    have l : a < i := lt_of_le_of_ne mem.1 (fun e => z (e ▸ (show a ∈ xs from ha)))
    have u : i < b := lt_of_le_of_ne mem.2 (fun e => z (e.symm ▸ (show b ∈ xs from hb)))
    exact ((D.source_seed E C j ord pos i).mpr (missing_iff.mpr ⟨z,⟨a,ha,l⟩,b,hb,u⟩)) (h _)
  · intro a x
    rw [D.source_domain E C j ord pos]
    rintro i _ ⟨z,⟨b,hb,m⟩,c,hc,n⟩
    exact z (a.out hb hc ⟨m.le,n.le⟩)

theorem bridge_eq (i : ℕ) : D.observe E j (s i) = D.into (s (kappa E j i)) :=
  D.axis _ _

theorem on_orbit (b : E.A) (i k : ℕ) :
    D.onMap E b (D.observe E j (s i)) = D.observe E j (s k) ↔
    E.act b (kappa E j i) = kappa E j k := by
  rw [D.bridge_eq,D.bridge_eq,onMap,D.along,D.incl.mono.injective.eq_iff,
    (seed_strictMono U).injective.eq_iff]

theorem source_tail {xs : Row} {l i : ℕ} (ord : xs.Pairwise (· < ·)) (pos : 0 < l)
    (a : ∀ x ∈ xs, x < i) :
    D.onMap E (eval C j (compile (xs,l))) (D.observe E j (s i)) = D.observe E j (s (i+l)) :=
  (D.on_orbit E j _ _ _).mpr (compiled_tail C j ord pos a)


end Representation
end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Representation.domain
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.source_domain
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.source_seed
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.source_total
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.source_tail
