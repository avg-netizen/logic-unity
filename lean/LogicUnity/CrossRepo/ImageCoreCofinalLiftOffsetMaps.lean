import LogicUnity.CrossRepo.ImageCoreCofinalLiftTopOffsets

/-!
# Reassigning successor indices

A replacement table may change lengths freely subject to order and
the comparisons tested by actual rows. The only comparisons needed
are equalities between a lower and an upper entry strictly before
the selected roof. In particular one can freely stretch the final
available offset of the whole diagram.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


structure OffsetMap (G : Finset Ω) (B : Ω → Ω) (i j : Ω → ℕ) : Prop where
  zero : ∀ x ∈ G, j x = 0 ↔ i x = 0
  strict : ∀ x ∈ G, ∀ y ∈ G, B x = B y → i x < i y → j x < j y
  match_iff : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 →
    ∀ u ∈ G, B u = x → ∀ v ∈ G, B v = y → v < z → (i u = i v ↔ j u = j v)

variable {reg : Reg Ω} {B : Ω → Ω} {i j w : Ω → ℕ} {P : Ω → Ω → Prop}

theorem FreeRuns.index_lt (s : FreeRuns reg G B i) (u : x ∈ G) (v : y ∈ G)
    (q : B x = B y) : x < y ↔ i x < i y := by
  have t := s.run_eq _ u
  rw [q] at t
  rw [← (run_strict reg (B y)).lt_iff_lt,t,s.run_eq _ v]

theorem TopOffsets.offsetMap (h : TopOffsets G i j n) (s : FreeRuns reg G B i) :
    OffsetMap G B i j := by
  refine ⟨fun _ u => h.zero u,fun _ u _ v _ => h.strict u v,?_⟩
  intro x a y b z c p u f _ v g r vz
  have t := (s.index_lt g c (r.trans (s.starts _ a _ b _ c p).2.symm)).mp vz
  have l := h.bound _ c
  have m : i v ≤ n := by omega
  rw [h.fix _ g m]
  exact ⟨fun e => (h.fix _ f (e.le.trans m)).trans e,
    fun e => (h.small f (e.le.trans m)).symm.trans e⟩

namespace OffsetMap
variable (o : OffsetMap G B i j) (s : FreeRuns reg G B i)
  (t : WeightedForest reg F (G.image B) a b d P w f)
local notation "g" => placeSegments reg f B j
include o s

theorem base (u : x ∈ G) : j x = 0 ↔ B x = x :=
  (o.zero _ u).trans (s.zero u)

theorem at_base (u : x ∈ G) (e : B x = x) : g x = f x := by
  rw [placeSegments,(o.base s u).mpr e,e];rfl

theorem within (u : x ∈ G) (v : y ∈ G) (q : B x = B y) : x < y ↔ j x < j y :=
  ⟨fun h => o.strict _ u _ v q ((s.index_lt u v q).mp h),fun h =>
    lt_of_not_ge (fun k => k.eq_or_lt.elim (fun e => h.ne (congrArg j e.symm))
      (fun e => h.not_gt (o.strict _ v _ u q.symm ((s.index_lt v u q.symm).mp e))))⟩

include t

theorem placed_strict (x) (u : x ∈ G) (y) (v : y ∈ G) (l : x < y) : g x < g y := by
  rcases (s.mono u v l.le).eq_or_lt with e|e
  · rw [placeSegments,placeSegments,e]
    exact run_strict reg _ ((o.within s u v e).mp l)
  exact FreeRuns.far t u v e 0

theorem placed_offset (u : x ∈ G) (v : y ∈ G) (e : B x = x)
    (r : g y = run reg (g x) m) : B y = x ∧ j y = m := by
  have l := (run_ge reg (g x) m).trans_eq r.symm
  have xy := le_of_not_gt fun k => l.not_gt (o.placed_strict s t _ v _ u k)
  have q := (s.mono u v xy).eq_of_not_lt fun p => (FreeRuns.far t u v p _).ne r.symm
  have b' := q.symm.trans e
  rw [o.at_base s u e,placeSegments,b'] at r
  exact ⟨b',(run_strict reg _).injective r⟩

end OffsetMap


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TopOffsets.offsetMap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OffsetMap.placed_offset

