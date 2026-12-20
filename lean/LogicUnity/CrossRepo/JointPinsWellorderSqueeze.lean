import LogicUnity.CrossRepo.JointPinsWellorderTransport

/-!
# Compressing a countable list to a bounded interval

The lower part stays fixed. On the tail take the pointwise smaller
of the original list and its copy in an uncountable interval.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


variable [WellFoundedLT α]

theorem place_countable (S T : Set α) (c : S.Countable) (u : Uncountable T) :
    Nonempty (S ↪o T) := by
  open Ordinal in
    rcases le_total (typeLT S) (typeLT T) with h|h
    · obtain ⟨e⟩ := type_le_iff'.mp h
      exact ⟨OrderEmbedding.ofStrictMono e (fun _ _ l => e.map_rel_iff.mpr l)⟩
    obtain ⟨e⟩ := type_le_iff'.mp h
    haveI := c.to_subtype
    exact (not_countable e.injective.countable).elim

structure Squeezes (b d : α) (x y : ℕ → α) : Prop where
  lower : ∀ i, y i ≤ x i
  bound : ∀ i, y i < d
  strict : ∀ i j, x i < x j → y i < y j
  mono : ∀ i j, x i ≤ x j → y i ≤ y j
  early : ∀ i, x i < b → y i = x i
  late : ∀ i, b ≤ x i → b ≤ y i

theorem squeeze (x : ℕ → α) (b d : α) (u : Uncountable (Set.Ico b d)) :
    ∃ y, Squeezes b d x y := by
  obtain ⟨e⟩ := place_countable _ _ (Set.countable_range x) u
  let c (i : ℕ) := e (⟨x i,Set.mem_range_self i⟩ : Set.range x)
  let y (i : ℕ) := min (x i) (c i).val
  refine ⟨y,fun _ => min_le_left ..,?_,?_,?_,?_,?_⟩
  · intro i
    exact (min_le_right ..).trans_lt (c i).prop.2
  · intro i j h
    have v : (c i).val < (c j).val := e.strictMono (show
      (⟨x i,Set.mem_range_self i⟩ : Set.range x) < ⟨x j,Set.mem_range_self j⟩ from h)
    exact lt_min ((min_le_left ..).trans_lt h) ((min_le_right ..).trans_lt v)
  · intro i j h
    have v : (c i).val ≤ (c j).val := e.monotone (show
      (⟨x i,Set.mem_range_self i⟩ : Set.range x) ≤ ⟨x j,Set.mem_range_self j⟩ from h)
    exact min_le_min h v
  · exact fun i h => min_eq_left (h.le.trans (c i).prop.1)
  exact fun i h => le_min h (c i).prop.1

def BoundedActivity (P : Problem) (x : ℕ → α) (n : ℕ) :=
  ∀ k i j, P.move k i j → x i < x j → k ≤ n

theorem Squeezes.solves {P : Problem} {x y : ℕ → α} {b d : α} (h : Squeezes b d x y)
    (s : P.Solves f x) (n : ℕ) (w : BoundedActivity P x n)
    (m : ∀ k, StrictMono (f k)) (v : ∀ k ≤ n, d ≤ f k b) : P.Solves f y := by
  refine ⟨fun i j p => h.strict i j (s.1 _ _ p),?_⟩
  intro k i j p
  rcases le_or_gt (x j) (x i) with l|l
  · exact (h.mono j i l).trans (m k).le_apply
  rcases lt_or_ge (x i) b with t|t
  · rw [h.early i t]
    exact (h.lower j).trans (s.2 _ _ _ p)
  exact (h.bound j).le.trans ((v k (w _ _ _ p l)).trans ((m k).monotone (h.late i t)))

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.squeeze
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Squeezes.solves
