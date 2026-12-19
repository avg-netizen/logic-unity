import LogicUnity.CrossRepo.RealizeBranchChain
import LogicUnity.CrossRepo.RealizePairCalibration

/-!
# The raw E chain has the elementary direct limit IterUlt U

Use the actual widths of children, including the two extra positions.
The general form also applies after completing a fixed row in each child. The maps
are the canonical inclusions. Their ranges are exactly initial segments,
strict at every step. The sizes and the maps on slots need no algebra.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic
open MixedIter (uniform Power prefixIso prefix_seed prefix_elementary liftIndex
  lift_comp lift_seed lift_range emb_el)

universe u v w
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
    {f : ℕ → ℕ}

local notation "s" => seed (M:=U)

abbrev Ix (f : ℕ → ℕ) (n : ℕ) := Fin (f n + 2)
abbrev Stage (f : ℕ → ℕ) (n : ℕ) := Power U (Ix f n)

def slotsIn (f : ℕ → ℕ) (n : ℕ) : Ix f n ↪o ℕ :=
  OrderEmbedding.ofStrictMono Fin.val (fun _ _ e => e)

def more (a : StrictMono f) (n : ℕ) : Ix f n ↪o Ix f (n+1) :=
  OrderEmbedding.ofStrictMono
    (Fin.castLE (Nat.add_le_add_right ((a) (Nat.lt_succ_self n)).le 2)) (fun _ _ e => e)

noncomputable def leg (f : ℕ → ℕ) (n : ℕ) : Stage U f n ↪o IterUlt U :=
  (liftIndex U (slotsIn f n)).trans (prefixIso U).symm.toOrderEmbedding

noncomputable def bond (a : StrictMono f) (n : ℕ) :
    Stage U f n ↪o Stage U f (n+1) := liftIndex U (more a n)

theorem leg_eq (n : ℕ) (x : Stage U f n) :
    prefixIso U (leg U f n x) = liftIndex U (slotsIn f n) x :=
  (prefixIso U).apply_symm_apply _

theorem leg_mark (n : ℕ) (i : Ix f n) :
    leg U f n (MixedIter.seed (uniform U (Ix f n)) i) = s i.val := by
  apply (prefixIso U).injective
  rw [leg_eq,lift_seed,prefix_seed]
  rfl

theorem leg_range (f : ℕ → ℕ) (n : ℕ) (x : IterUlt U) :
    x ∈ Set.range (leg U f n) ↔ x < s (f n+2) := by
  have test (i : ℕ) : i ∈ Set.range (slotsIn f n) ↔ i < f n+2 :=
    ⟨by rintro ⟨k,rfl⟩;exact k.isLt,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  rw [slots_below]
  simp_rw [←test]
  change _ ↔ ∀ i ∈ MixedIter.support (uniform U ℕ) (prefixIso U x), i ∈ Set.range (slotsIn f n)
  rw [←lift_range]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(leg_eq U n p).symm⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,(prefixIso U).injective ((leg_eq U n _).trans hp)⟩

theorem compatible (a : StrictMono f) :
    Compatible (fun n => bond U a n) (fun n => leg U f n) := by
  intro n x
  apply (prefixIso U).injective
  rw [leg_eq,leg_eq]
  exact (lift_comp U (slotsIn f (n+1)) (more a n) x).symm

theorem bond_range (a : StrictMono f) (n : ℕ)
    (x : Stage U f (n+1)) :
    x ∈ Set.range (bond U a n) ↔
      x < MixedIter.seed (uniform U (Ix f (n+1)))
        ⟨f n+2,Nat.add_lt_add_right (a (Nat.lt_succ_self n)) 2⟩ := by
  rw [←(leg U f (n+1)).lt_iff_lt,leg_mark,←leg_range U f n]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(compatible U a n y).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,(leg U f (n+1)).injective ((compatible U a n y).trans hy)⟩

theorem full (a : StrictMono f) (x : IterUlt U) :
    ∃ n y, leg U f n y = x := by
  obtain ⟨n,h⟩ := seed_cofinal U x
  exact ⟨n,(leg_range U f n x).mpr (h.trans (seed_strictMono U
    (by have : n ≤ f n := a.le_apply; omega)))⟩

variable [WellFoundedLT Ω]

theorem leg_el (f : ℕ → ℕ) (n : ℕ) : Elementary (leg U f n) := by
  have e : Elementary (prefixIso U).symm := by
    intro φ t
    have a := prefix_elementary U φ ((prefixIso U).symm ∘ t)
    rw [show prefixIso U ∘ ((prefixIso U).symm ∘ t) = t from
      funext fun _ => (prefixIso U).apply_symm_apply _] at a
    exact a.symm
  exact e.comp (emb_el (uniform U (Ix f n)) (uniform U ℕ) (slotsIn f n).strictMono
    (fun _ => rfl))

theorem bond_el (a : StrictMono f) (n : ℕ) :
    Elementary (bond U a n) :=
  emb_el (uniform U (Ix f n)) (uniform U (Ix f (n+1))) (more a n).strictMono (fun _ => rfl)

theorem colimit (a : StrictMono f)
    {Z : Type v} [LinearOrder Z] [WellFoundedLT Z] (g : ∀ i, Stage U f i → Z)
    (c : Compatible (fun n => bond U a n) g) (e : ∀ n, Elementary (g n)) :
    ∃! G : IterUlt U → Z, Elementary G ∧ ∀ n x, G (leg U f n x) = g n x := by
  haveI : ∀ i, Nonempty (Stage U f i) := fun i =>
    ⟨MixedIter.seed (uniform U (Ix f i)) ⟨0,by omega⟩⟩
  exact (compatible U a).colimit (full U a) (leg_el U f) c e


theorem raw_colimit {P : Pat} (v : Valid P) (l : Raw.case P = .limit)
    {Z : Type v} [LinearOrder Z] [WellFoundedLT Z] (g : ∀ i, Stage U (width P) i → Z)
    (a : Compatible (fun n => bond U (grows v l) n) g) (e : ∀ n, Elementary (g n)) :
    ∃! G : IterUlt U → Z, Elementary G ∧ ∀ n x, G (leg U (width P) n x) = g n x :=
  colimit U (grows v l) g a e

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.leg_mark
#print axioms LogicUnity.CrossRepo.RealizeBranches.leg_range
#print axioms LogicUnity.CrossRepo.RealizeBranches.compatible
#print axioms LogicUnity.CrossRepo.RealizeBranches.bond_range
#print axioms LogicUnity.CrossRepo.RealizeBranches.full
#print axioms LogicUnity.CrossRepo.RealizeBranches.leg_el
#print axioms LogicUnity.CrossRepo.RealizeBranches.bond_el
#print axioms LogicUnity.CrossRepo.RealizeBranches.colimit

#print axioms LogicUnity.CrossRepo.RealizeBranches.raw_colimit
