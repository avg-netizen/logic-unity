import LogicUnity.CrossRepo.RealizeObserverContext

/-!
# Bounded observations give a finite projection and cofinal observations give equality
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


variable (V : Set (IterUlt U))

theorem prec_mono : StrictMono (precision H) := precision_mono (E:=initial H) (root H) H

omit [WellFoundedLT Ω] in
theorem below (x : IterUlt U) (i : ℕ) : depth H x < precision H i ↔ x < s i := by
  rw [depth,Finset.sup_lt_iff (show ⊥ < precision H i from Nat.succ_pos _),slots_below]
  exact forall₂_congr fun k _ => (prec_mono H).lt_iff_lt

omit [WellFoundedLT Ω] in
theorem depth_mono : Monotone (depth H (U:=U)) := by
  intro x y l
  rw [depth,Finset.sup_le_iff]
  intro i b
  exact le_of_not_gt fun v => lt_irrefl i ((slots_below x i).mp
    (l.trans_lt ((below H y i).mp v)) i b)

omit [WellFoundedLT Ω] in
theorem bounded_iff : BddAbove (depth H '' V) ↔ BddAbove V := by
  constructor
  · rintro ⟨i,u⟩
    refine ⟨s (i+1),fun x h => ((below H x _).mp ?_).le⟩
    exact (u ⟨x,h,rfl⟩).trans_lt (Nat.lt_succ_self i |>.trans_le (prec_mono H).le_apply)
  rintro ⟨x,l⟩
  exact ⟨depth H x,by rintro _ ⟨y,h,rfl⟩; exact depth_mono H (l h)⟩

omit [WellFoundedLT Ω] in
theorem one_level (n : ℕ) (b : ∀ x ∈ V, depth H x ≤ n) (t : n = 0 ∨ n ∈ depth H '' V)
    (a c : Code) : Match H V a c ↔ residue n a = residue n c := by
  refine ⟨fun h => ?_,fun u x v => lower (b x v) u⟩
  rcases t with rfl|⟨x,d,rfl⟩
  · have p := bounds 0 a
    have q := bounds 0 c
    simp only [pow_zero] at p q
    omega
  exact h x d

include L H

theorem bounded (h : BddAbove V) :
    ∃ n, (n = 0 ∨ n ∈ depth H '' V) ∧ ∀ a b,
      Contextual D V C j a b ↔ residue n a = residue n b := by
  have r := (bounded_iff H V).mpr h
  by_cases z : V.Nonempty
  · have q : sSup (depth H '' V) ∈ depth H '' V := Nat.sSup_mem (z.image _) r
    refine ⟨_,.inr q,fun a b => ?_⟩
    rw [all_contexts D j L H,one_level H V _ (fun x v => le_csSup r (Set.mem_image_of_mem _ v))
      (.inr q)]
  refine ⟨0,.inl rfl,fun a b => ?_⟩
  rw [all_contexts D j L H,one_level H V 0 (fun x v => (z ⟨x,v⟩).elim) (.inl rfl)]

theorem unbounded (h : ¬BddAbove V) (a b : Code) :
    Contextual D V C j a b ↔ W a = W b := by
  rw [all_contexts D j L H,equality H j L]
  refine ⟨fun t n => ?_,fun t x _ => t _⟩
  obtain ⟨i,⟨x,u,rfl⟩,d⟩ := not_bddAbove_iff.mp (mt (bounded_iff H V).mp h) n
  exact lower d.le (t x u)

theorem whole (a b : Code) :
    Contextual D Set.univ C j a b ↔ W a = W b := by
  apply unbounded D j L H
  rw [not_bddAbove_iff]
  intro x
  obtain ⟨i,t⟩ := seed_cofinal U x
  exact ⟨_,Set.mem_univ _,t⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.below
#print axioms LogicUnity.CrossRepo.RealizeObservers.depth_mono
#print axioms LogicUnity.CrossRepo.RealizeObservers.bounded_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.one_level
#print axioms LogicUnity.CrossRepo.RealizeObservers.bounded
#print axioms LogicUnity.CrossRepo.RealizeObservers.unbounded
#print axioms LogicUnity.CrossRepo.RealizeObservers.whole
