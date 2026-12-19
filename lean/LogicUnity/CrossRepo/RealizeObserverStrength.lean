import LogicUnity.CrossRepo.RealizeObserverRows

/-!
# What total Laver F says about idempotent witnesses

Application to a finite name always gives an idempotent, but may
give the identity profile. Excluding this for the generator alone
is equivalent to total F. A finite first-movement test and each
specified image admit a description without total F or a measure.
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

variable {P Q R : Ultrafilter Stack} {x y z : Y}


open LaverDoughertyJech

theorem atmark_before (p : AtMark P i) (q : AtMark Q k) : Before P Q ↔ i < k := by
  rw [Before,Same,p.2,q.2,edge_comp,edge_inj,min_eq_left_iff,edge_inj,lt_iff_le_and_ne]

theorem same_edge (p : Point) (i : ℕ) :
    app p (edge i) = edge i ↔ p.val (i+1) = 2^(i+1) := by
  rw [←width_full]
  constructor
  · intro e
    have h := (edge_at i).app_top p (i+1)
    rw [e,edge_at] at h
    have t := width_le p (i+1)
    omega
  intro h
  have t : At (app p (edge i)) i := by
    intro n
    rw [(edge_at i).app_top]
    refine ⟨fun l => le_of_not_gt fun u => ?_,fun l => (width_le p n).trans l⟩
    have v := (width_mono p) (Nat.succ_le_of_lt u)
    exact Nat.not_succ_le_self i (h.ge.trans (v.trans l))
  exact finite_unique t (edge_at _) (idem_app _ _ (idem_edge _)) (idem_edge _)

theorem fixed_profile (h : AtMark P i) (c : Code) :
    Same (liftList c P) P ↔ (codePoint c).val (i+1) = 2^(i+1) := by
  rw [Same,lift_profile,h.2,same_edge]

theorem test_at (p : Point) (i : ℕ) :
    At p i ↔ p.val i = 2^i ∧ p.val (i+1) ≠ 2^(i+1) := by
  refine ⟨fun h => ⟨(h i).mpr le_rfl,fun e => (Nat.not_succ_le_self i)
    ((h _).mp e)⟩,fun h n => ?_⟩
  exact ⟨fun r => le_of_not_gt fun l => h.2 (earlier p top (Nat.succ_le_of_lt l) r),
    fun l => earlier p top l h.1⟩

theorem first_profile (p : AtMark P i) (c : Code) : FirstMove c P ↔ At (codePoint c) i := by
  rw [FirstMove,fixed_profile p,test_at]
  refine ⟨fun h => ⟨?_,h.1⟩,fun h => ⟨h.2,?_⟩⟩
  · cases i with
    | zero =>
      have e := RealizeLaverLimit.range (codePoint c) 0
      simp only [pow_zero] at e ⊢
      omega
    | succ i =>
      obtain ⟨Q,q⟩ := attainable i
      exact (fixed_profile q c).mp (h.2 Q ⟨i,q⟩ ((atmark_before q p).mpr (Nat.lt_succ_self _)))
  rintro Q ⟨k,q⟩ l
  exact (fixed_profile q c).mpr (earlier _ top (Nat.succ_le_of_lt
    ((atmark_before q p).mp l)) h.1)

theorem step_profile (p : AtMark P i) (q : AtMark Q k) (c : Code) :
    Same (liftList c P) Q ↔ At (app (codePoint c) (RealizeLaverLimit.pin i)) k := by
  rw [Same,lift_profile,p.2,q.2]
  have e : At (app (codePoint c) (edge i)) k ↔
      At (app (codePoint c) (RealizeLaverLimit.pin i)) k := by
    have d : At (RealizeLaverLimit.pin i) i := pin_at i
    exact forall_congr' fun n => by rw [(edge_at i).app_top,d.app_top]
  rw [←e]
  exact ⟨fun r => r.symm ▸ edge_at k,fun t =>
    finite_unique t (edge_at k) (idem_app _ _ (idem_edge i)) (idem_edge k)⟩

theorem finite_iff (p : FreeIdem P) : Finite P ↔ lim P profile ≠ top := by
  refine ⟨by rintro ⟨i,h⟩; rw [h.2];exact (edge_at i).ne,fun d => ?_⟩
  obtain ⟨n,e⟩ := ((idempotents _).mp (idem_of p)).resolve_left d
  exact ⟨n,p,e⟩

theorem total_action (c : Code) :
    (∀ P, Finite P → Finite (liftList c P)) ↔ Regular (codePoint c) := by
  constructor
  · intro h k
    obtain ⟨P,p⟩ := attainable k
    have z := (finite_iff (lift_idempotent c p.1)).mp (h P ⟨k,p⟩)
    rw [lift_profile,p.2] at z
    by_contra! b
    exact z (RealizeLaverLimit.ext _ _ fun n => ((edge_at k).app_top _ _).mpr (b n))
  rintro r P ⟨k,p⟩
  rw [finite_iff (lift_idempotent c p.1),lift_profile,p.2]
  exact r.preserve (edge_at k).ne

theorem generator_iff :
    (∀ P, Finite P → Finite (liftList .gen P)) ↔ FTotal := by
  rw [total_action]
  exact ⟨fun h => criterion.mpr ⟨_,pin_ne 0,h⟩,fun h => regular_word (leveled_of_F h) _⟩

theorem action_iff :
    (∀ c P, Finite P → Finite (liftList c P)) ↔ FTotal :=
  ⟨fun h => generator_iff.mp (h .gen),fun h c => (total_action c).mpr
    (regular (leveled_of_F h) _)⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.same_edge
#print axioms LogicUnity.CrossRepo.RealizeObservers.fixed_profile
#print axioms LogicUnity.CrossRepo.RealizeObservers.first_profile
#print axioms LogicUnity.CrossRepo.RealizeObservers.step_profile
#print axioms LogicUnity.CrossRepo.RealizeObservers.finite_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.total_action
#print axioms LogicUnity.CrossRepo.RealizeObservers.generator_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.action_iff
