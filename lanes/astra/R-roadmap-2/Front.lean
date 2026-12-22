import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.JointPinsRankProducts
import LogicUnity.CrossRepo.AppReverseF

/- A finite, executable replacement for a single least chart on unlabelled dyadic tapes.
   A search for one completion at each surviving prefix bounds the next entry.
   Do not prune prefixes merely because another prefix is smaller. -/
namespace LogicUnity.CrossRepo.RoadmapFront
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeTapePointwise OmegaLinedSeeds
open AppDyadicCritical (Leveled)
open JointPinsRoom.Full.Limit.Stages.Hierarchy

theorem rank_counter {o : Ordinal.{u}} (ho : Order.IsSuccPrelimit o)
    (e : RankEmbedding o) (h : MovesObject e) :
    Valid Counter.tape ∧ ¬ ∃ xs, Least Counter.tape xs :=
  ⟨Counter.valid, Counter.no_least (AppReverseF.leveled_iff_ftotal.mpr (rank_total (ho := ho) e h))⟩

variable (H : Leveled) (P : Pat)

def possible (xs : List ℕ) (n : ℕ) : Prop :=
  ∃ ys ∈ pool P n, xs <+: ys
instance (xs : List ℕ) (n : ℕ) : Decidable (possible P xs n) := by
  unfold possible
  infer_instance

include H in
theorem found {xs : List ℕ} (p : Project P xs) : ∃ n, possible P xs n := by
  obtain ⟨ys,a,s⟩ := p.extend H
  exact ⟨_,ys,pool_iff.mpr ⟨a,le_rfl⟩,s⟩

def cost (H : Leveled) (P : Pat) (xs : List ℕ) : ℕ :=
  if h : localCheck P xs = true then Nat.find (found H P ((localCheck_iff ..).mp h)) else 0

def budget (H : Leveled) (P : Pat) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let b := budget H P i
    (((List.range (b+1)).sublistsLen i).map (cost H P)).foldr max 0

def MinimalChart (xs : List ℕ) :=
  Admitted P xs ∧ ∀ ys, Admitted P ys → List.Forall₂ (· ≤ ·) ys xs → ys = xs

variable {P} {xs : List ℕ}
include H in
theorem bound (m : MinimalChart P xs) (i : ℕ) (hi : i < xs.length) :
    read xs i ≤ budget H P (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let b := budget H P i
    let u := xs.take i
    have p : Project P u := RealizeTapePointwise.restrict m.1 (List.take_prefix ..)
    have l : u.length = i := List.length_take_of_le hi.le
    have inc : u ⊆ List.range (b+1) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.mem_range, ← read_pos hj, read_prefix (List.take_prefix ..) hj]
      cases i with
      | zero => omega
      | succ k =>
        have e := ih k (by omega) (by omega)
        apply Nat.lt_succ_of_le
        by_cases f : j = k
        · exact f ▸ e
        · exact (read_lt m.1.sorted (by omega : j < k) (by omega)).le.trans e
    have um : u ∈ (List.range (b+1)).sublistsLen i :=
      List.mem_sublistsLen.mpr ⟨List.sublist_of_subperm_of_pairwise
        (p.sorted.nodup.subperm inc) p.sorted List.pairwise_lt_range,l⟩
    have c : possible P u (cost H P u) := by
      unfold cost
      rw [dif_pos ((localCheck_iff ..).mpr p)]
      exact Nat.find_spec _
    obtain ⟨ys,y,s⟩ := c
    obtain ⟨a,d⟩ := in_pool.mp y
    have cb : cost H P u ≤ budget H P (i+1) := by
      rw [budget]
      exact RealizeRowSolver.mem_max (List.mem_map_of_mem um)
    have len := a.length.trans m.1.length.symm
    by_contra! t
    have eq : ys = xs := by
      apply m.2 _ a
      apply (pointwise_iff len).mpr
      intro j hj
      by_cases e : j < i
      · have r : j < u.length := by omega
        exact ((read_prefix s r).symm.trans (read_prefix (List.take_prefix ..) r)).le
      · have w : read ys j < read xs i := by
          rw [read_pos hj]
          exact ((d _ (List.getElem_mem _)).trans cb).trans_lt t
        rcases (le_of_not_gt e).eq_or_lt with rfl|g
        · exact w.le
        · exact (w.trans (read_lt m.1.sorted g (by omega))).le
    subst ys
    rw [read_pos hi] at t
    exact t.not_ge ((d _ (List.getElem_mem _)).trans cb)

def below (ys xs : List ℕ) : Prop :=
  ∀ j ∈ List.range ys.length, read ys j ≤ read xs j
instance (ys xs : List ℕ) : Decidable (below ys xs) := by unfold below; infer_instance

def front (H : Leveled) (P : Pat) : List (List ℕ) :=
  let L := pool P (budget H P (P.length+2))
  L.filter (fun x => decide (∀ y ∈ L, below y x → y = x))

include H in
theorem exact_front : xs ∈ front H P ↔ MinimalChart P xs := by
  unfold front
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨a,b⟩ := in_pool.mp h
    refine ⟨a,fun ys c u => t ys (in_pool.mpr ⟨c,?_⟩) ?_⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
      have l := c.length.trans a.length.symm
      have d := (pointwise_iff l).mp u i hi
      rw [read_pos hi,read_pos (hi.trans_eq l)] at d
      exact d.trans (b _ (List.getElem_mem _))
    · exact fun i hi => (pointwise_iff (c.length.trans a.length.symm)).mp u i (List.mem_range.mp hi)
  · intro m
    refine ⟨in_pool.mpr ⟨m.1,?_⟩,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      let j := P.length+1
      have l := m.1.length
      have d := bound H m j (by unfold j; omega)
      rw [← read_pos hi]
      rcases (show i ≤ j by unfold j; omega).eq_or_lt with rfl|t
      · exact d
      · exact (read_lt m.1.sorted t (by unfold j; omega)).le.trans d
    · intro y hy u
      have a := (in_pool.mp hy).1
      exact m.2 y a ((pointwise_iff (a.length.trans m.1.length.symm)).mpr
        (fun i hi => u i (List.mem_range.mpr hi)))

#print axioms rank_counter
#print axioms exact_front
end LogicUnity.CrossRepo.RoadmapFront
