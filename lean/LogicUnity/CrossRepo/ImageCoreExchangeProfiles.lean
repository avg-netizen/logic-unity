import LogicUnity.CrossRepo.ImageCoreExchangeSteps
import Mathlib.Order.WellQuasiOrder

/-!
# Simultaneous comparison with every roof over a cut

The signature of a finite list consists of its own truth value and
the first failing height above the cut, truncated at d. There are
finitely many lists and strides to consider on a fixed finite set.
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
variable {U V W : List Ω} {s t o : Ω}


open Classical in
noncomputable def expires (q d : Ω) (xs : List Ω) (l : ℕ) : Ω :=
  wellFounded_lt.min {z | z = d ∨ (q ≤ z ∧ ¬ Fact (xs ++ [z]) l)} ⟨d,.inl rfl⟩

variable (reg : Reg Ω)

include reg in
theorem expires_iff (v : Cut q) (lo : ∀ x ∈ xs, x < q) (l : ℕ) (qy : q ≤ y) (yd : y < d) :
    Fact (xs ++ [y]) l ↔ y < expires q d xs l := by
  let V := {z | z = d ∨ (q ≤ z ∧ ¬ Fact (xs ++ [z]) l)}
  constructor
  · intro t
    by_contra! k
    have m : expires q d xs l ∈ V := wellFounded_lt.min_mem V _
    rcases m with i|⟨u,w⟩
    · exact yd.not_ge (i ▸ k)
    exact w (Cut.descend reg v u k lo t)
  intro i
  by_contra h
  exact wellFounded_lt.not_lt_min V (show y ∈ V from Or.inr ⟨qy,h⟩) i

def profileTests (F : Finset Ω) : Finset (List Ω × ℕ) :=
  (F.sort (· ≤ ·)).sublists.toFinset.biUnion fun xs =>
    (Finset.range (xs.length+1)).image fun l => (xs,l)

omit [WellFoundedLT Ω] in
theorem profileTests.mem (pw : xs.Pairwise (· < ·)) (i : ∀ z ∈ xs, z ∈ F)
    (l₀ : l ≤ xs.length) : (xs,l) ∈ profileTests F :=
  Finset.mem_biUnion.mpr ⟨xs,sorted_test pw i,Finset.mem_image.mpr
    ⟨l,Finset.mem_range.mpr (by omega),rfl⟩⟩

open Classical in
noncomputable def score (q d : Ω) (f : Ω → Ω) (w : List Ω × ℕ) : ℕ × Ω :=
  (if Fact (w.1.map f) w.2 then 1 else 0, expires q d (w.1.map f) w.2)

def Dominates (q d : Ω) (F : Finset Ω) (f g : Ω → Ω) : Prop :=
  ∀ (xs : List Ω) l, (∀ z ∈ xs, z ∈ F) →
    (Fact (xs.map f) l → Fact (xs.map g) l) ∧
    ∀ y, q ≤ y → y < d → Fact (xs.map f ++ [y]) l → Fact (xs.map g ++ [y]) l

include reg in
theorem dominates_of_score (v : Cut q) (lo : ∀ x ∈ F, x < q)
    (i : StrictMono f) (j : StrictMono g) (a : f q = q) (b : g q = q)
    (e : ∀ w ∈ profileTests F, score q d f w ≤ score q d g w) :
    Dominates q d F f g := by
  intro xs l sub
  have r : (xs.map f).Pairwise (· < ·) → xs.Pairwise (· < ·) :=
    fun m => (List.pairwise_map.mp m).imp (fun h => i.lt_iff_lt.mp h)
  have low (h : Ω → Ω) (m : StrictMono h) (u : h q = q) : ∀ z ∈ xs.map h, z < q := by
    intro z k
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp k
    exact (m (lo _ (sub _ t))).trans_eq u
  constructor
  · intro old
    have t := fact_shape old
    have k := t.2.2
    rw [List.length_map] at k
    have u := (e _ (profileTests.mem (l:=l) (r t.1) sub (by omega))).1
    by_contra h
    simp [score,old,h] at u
  intro y qy yd old
  have t := fact_shape old
  have k := t.2.2
  simp only [List.length_append,List.length_map,List.length_singleton] at k
  have u := (e _ (profileTests.mem (l:=l)
    (r (List.pairwise_append.mp t.1).1) sub (by omega))).2
  exact (expires_iff reg v (low g j b) l qy yd).mpr
    (((expires_iff reg v (low f i a) l qy yd).mp old).trans_le u)

include reg in
theorem profile_subsequence (v : Cut q) (lo : ∀ x ∈ F, x < q) (T : ℕ → Ω → Ω)
    (i : ∀ n, StrictMono (T n)) (a : ∀ n, T n q = q) (d : Ω) :
    ∃ k : ℕ ↪o ℕ, ∀ m n, m ≤ n → Dominates q d F (T (k m)) (T (k n)) := by
  let P := ↥(profileTests F)
  have w : @WellQuasiOrdered (P → ℕ × Ω) (· ≤ ·) :=
    WellQuasiOrdered.pi (α:=fun _ : P => ℕ × Ω) (r:=fun _ => (· ≤ ·))
      (fun _ => wellQuasiOrdered_le)
  obtain ⟨k,h⟩ := w.exists_monotone_subseq (fun n p => score q d (T n) p.1)
  exact ⟨k,fun m n l => dominates_of_score reg v lo (i _) (i _) (a _) (a _)
    (fun y z => h m n l ⟨y,z⟩)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.expires_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.profileTests.mem
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.dominates_of_score
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.profile_subsequence
