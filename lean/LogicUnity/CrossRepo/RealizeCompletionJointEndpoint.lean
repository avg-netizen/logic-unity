import LogicUnity.CrossRepo.RealizeCompletionPairTransport

/-!
# The endpoint must join the simultaneous minima under F and R

At the least possible roof the same original choice works for
all the requests iff both transport directions hold there with
the earlier positions fixed. At B = 4 the reverse test alone
is the four-point synchronization problem.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

def Inclusive (H : Leveled) (m e : ℕ) (f : (initial H).A) : Prop :=
  Joint H m e f ∧ Lowest H (anchor m) e f (anchor m)

theorem inclusive_iff
    (a : ∀ i, 1 < i → i < mark m → MinimalChart (prior m i k) (levels m k))
    (d : LeastEnd H (anchor m) (high k) p) :
    Inclusive H m (high k) (winner H (anchor m) (high k) p) ↔
      ∀ i, 1 < i → i < mark m → Both H m i k p := by
  obtain ⟨y,t⟩ := d.solver H
  constructor
  · intro h i u v
    apply (both_iff (a i u v) u v d).mpr
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [values_pow m (by omega : j < mark m)]
    rw [mark_eq] at v
    exact h.1.2 j (by omega) (by omega)
  intro h
  refine ⟨⟨y,fun j u v => ?_⟩,t⟩
  have w : j+1 < mark m := by rw [mark_eq];omega
  have l : 1 < j+1 := by omega
  have z := (both_iff (a _ l w) l w d).mp (h _ l w)
  rwa [values_pow m (by omega : j < mark m)] at z

/-- Both hypotheses are false under `Leveled` (`Raised.not_universal` in `CodexForwardCounter`; `ReverseExample.reverse_false`), so this
says nothing about `Inclusive`. Without them `inclusive_iff` still holds. -/
theorem inclusive_of_both (f : Universal H) (r : ∀ P i, Step P i → Descends H P i) (m : ℕ) :
    ∃ K, ∀ k > K, ∃ p, LeastEnd H (anchor m) (high k) p ∧
      Inclusive H m (high k) (winner H (anchor m) (high k) p) := by
  obtain ⟨K,h⟩ := common H m
  refine ⟨K,fun k t => ?_⟩
  have a := h k t
  obtain ⟨l,u⟩ := common_large a
  obtain ⟨p,d⟩ := exists_end H l u
  refine ⟨p,d,(inclusive_iff (fun i _ => a i) d).mpr (fun i g w => ?_)⟩
  have s := (active k g w).1
  have b := (exact_front H).mpr (least_chart (a _ w) g w d)
  exact ⟨f _ _ s _ b,(r _ _ s).stays _⟩

theorem quad_together (H : Leveled) (h : 0 < b) :
    Together H b e 2 ↔ ∃ f, Pair H b e f ∧ Lowest H b e f b ∧
      ∀ r, Triple b e r → (initial H).act f 2 ≤ r := by
  constructor
  · rintro ⟨f,t,g,w⟩
    refine ⟨f,t,g,fun r c => ?_⟩
    obtain ⟨z,q⟩ := (triple_iff_quad H).mp c
    obtain ⟨y,u,d,_⟩ := q.lift H h
    exact (w _ u).trans_eq d
  rintro ⟨f,t,g,w⟩
  exact ⟨f,t,g,fun _ u => w _ (u.quad.triple H)⟩

theorem four_together (H : Leveled) : Together H 4 e 2 ↔ Simultaneous 4 e := by
  constructor
  · rintro ⟨f,t,g,w⟩
    exact ⟨_,_,t.least_iff.mpr ⟨w,g⟩⟩
  rintro ⟨x,y,h⟩
  obtain ⟨f,d,a,b⟩ := h.1.lift H (by decide)
  rw [←a,←b] at h
  obtain ⟨w,z⟩ := d.least_iff.mp h
  exact ⟨_,d,z,w⟩

theorem first_reverse (a : MinimalChart (prior 0 2 k) (levels 0 k))
    (d : LeastEnd H 4 (high k) p) :
    Stays H (tape 0 2 k) (index 0 k) (levels 0 k ++ [p]) ↔ Simultaneous 4 (high k) :=
  (reverse_iff a (by decide) (by decide) d).trans (four_together H)

theorem first_reverse_fails (H : Leveled) (h : 0 < k) (b : 4 < Force.start k)
    (x : Triple 2 4 (Force.start k)) (w : ¬ Simultaneous 4 (high k)) :
    Step (tape 0 2 k) (index 0 k) ∧ ¬ Descends H (tape 0 2 k) (index 0 k) := by
  have a := initial_stage (m:=0) (i:=2) h b (by decide) x
  obtain ⟨p,d⟩ := exists_end H (anchor_one 0) (anchor_lt a)
  exact ⟨(active k (by decide) (by decide)).1,fun g =>
    w ((first_reverse a d).mp (g.stays _))⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.inclusive_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.inclusive_of_both
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.first_reverse
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.first_reverse_fails
