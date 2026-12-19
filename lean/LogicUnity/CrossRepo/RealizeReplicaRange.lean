import LogicUnity.CrossRepo.RealizeReplicaNormalize

/-!
# Exact range of a periodically repeated insertion

Below the cut the missing positions form one finite interval.
In the band a nonempty request creates cofinally many missing positions.
Membership is decided with one remainder and an interval test.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

def reduce (b t y : ℕ) := if y < b then y else b + (y-b)%t

theorem reduce_lt (p : 0 < t) (b y : ℕ) : reduce b t y < b+t := by
  unfold reduce
  split
  · omega
  exact Nat.add_lt_add_left (Nat.mod_lt _ p) _

theorem reduce_add (t : ℕ) {y : ℕ} (l : b ≤ y) :
    reduce b t (y+t) = reduce b t y := by
  rw [reduce,reduce,if_neg (by omega),if_neg (by omega),show y+t-b=y-b+t by omega,
    Nat.add_mod_right]

namespace Band
variable (h : Band a r t f)
include h

theorem next {y : ℕ} (l : f a ≤ y) : y+t ∈ Set.range f ↔ y ∈ Set.range f := by
  constructor
  · rintro ⟨x,e⟩
    have b : a+r ≤ x := h.mono.le_iff_le.mp (by rw [h.slide _ le_rfl,e];omega)
    rw [h.pull _ b] at e
    exact ⟨_,Nat.add_right_cancel e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x+r,h.slide _ (h.mono.le_iff_le.mp l)⟩

theorem reduce_range (y : ℕ) : y ∈ Set.range f ↔ reduce (f a) t y ∈ Set.range f := by
  have p := h.end_pos
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases l : y < f a
    · rw [reduce,if_pos l]
    by_cases low : y < f a+t
    · rw [reduce,if_neg l,Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le (by omega)]
    have b : f a ≤ y-t := by omega
    have z := h.next b
    have w := reduce_add t b
    rw [Nat.sub_add_cancel (by omega : t ≤ y)] at z w
    rw [z,w]
    exact ih _ (by omega)

theorem compare_range (n : StrictMono g) (e : ∀ x ≤ a+r, f x = g x) (y : ℕ) :
    y ∈ Set.range f ↔ reduce (f a) t y ∈ Set.range g := by
  rw [h.reduce_range]
  have b := reduce_lt h.end_pos (f a) y
  rw [←h.slide a le_rfl] at b
  constructor
  · rintro ⟨x,m⟩
    have l := h.mono.lt_iff_lt.mp (m.trans_lt b)
    exact ⟨x,(e x l.le).symm.trans m⟩
  · rintro ⟨x,m⟩
    have l := n.lt_iff_lt.mp (m.trans_lt (b.trans_eq (e _ le_rfl)))
    exact ⟨x,(e x l.le).trans m⟩

end Band

theorem bump_image (i d y : ℕ) :
    y ∈ Set.range (bump i d) ↔ y ≤ i ∨ i+d < y := by
  constructor
  · rintro ⟨x,rfl⟩
    unfold bump;split <;> omega
  · rintro (h|h)
    · exact ⟨y,if_neg h.not_gt⟩
    exact ⟨y-d,by rw [bump,if_pos (by omega),Nat.sub_add_cancel (by omega)]⟩

def project (m a i d : ℕ) :=
  let b := bump (i+1) d a
  reduce b (m+d+1-b)

theorem stretch_band (c : a ≤ m) (e : i < m) (d : ℕ) :
    Band a (m+1-a) (m+d+1-bump (i+1) d a) (stretchAt m a i d) ∧
    ∀ x ≤ m+1, stretchAt m a i d x = bump (i+1) d x := by
  have p : 0 < m+1-a := by omega
  have l : bump (i+1) d a ≤ m+d+1 := by unfold bump;split <;> omega
  have b : bump (i+1) d (a+(m+1-a)) = bump (i+1) d a+(m+d+1-bump (i+1) d a) := by
    rw [Nat.add_sub_of_le (by omega),Nat.add_sub_of_le l,bump,if_pos (by omega)];omega
  exact ⟨repeat_band p (bump_increasing _ _) b,fun x u => repeat_initial p b x (by omega)⟩

theorem interval (c : a ≤ m) (e : i < m) (d y : ℕ) :
    y ∈ Set.range (stretchAt m a i d) ↔
      project m a i d y ≤ i+1 ∨ i+1+d < project m a i d y := by
  obtain ⟨u,v⟩ := stretch_band c e d
  rw [u.compare_range (bump_increasing (i+1) d) (fun x l => v x (by omega)) y,
    v a (by omega),bump_image]
  rfl

theorem below (c : a ≤ m) (lt : i+1 < a) (d : ℕ) :
    stretchAt m a i d = bump (i+1) d := by
  have l : Band a (m+1-a) (m+d+1-bump (i+1) d a) (bump (i+1) d) := by
    refine ⟨by omega,bump_increasing _ _,fun x h => ?_⟩
    simp only [bump,if_pos lt,if_pos (show i+1 < x by omega),
      if_pos (show i+1 < x+(m+1-a) by omega)]
    omega
  exact (l.unique _ (fun _ _ => rfl)).symm

theorem replica_gap (c : a ≤ i+1) (e : i < m) (p : 0 < d) (q : ℕ) :
    i+2 + q*(m+d+1-a) ∉ Set.range (stretchAt m a i d) := by
  rw [interval (by omega) e]
  have z : project m a i d (i+2+q*(m+d+1-a)) = i+2 := by
    simp only [project,bump,if_neg c.not_gt,reduce,if_neg (show ¬i+2+q*(m+d+1-a)<a by omega),
      show i+2+q*(m+d+1-a)-a = i+2-a+q*(m+d+1-a) by omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show i+2-a<m+d+1-a by omega)]
    omega
  rw [z];omega

theorem cofinal_gaps (c : a ≤ m) (e : i < m) :
    (∀ k, ∃ z > k, z ∉ Set.range (stretchAt m a i d)) ↔ a ≤ i+1 ∧ 0 < d := by
  constructor
  · intro h
    constructor
    · by_contra! b
      obtain ⟨z,l,w⟩ := h (i+1+d)
      rw [below c b,bump_image] at w
      exact w (Or.inr l)
    · by_contra! b
      obtain ⟨z,_,w⟩ := h 0
      rw [interval c e] at w
      omega
  · rintro ⟨u,p⟩ k
    have l : k ≤ k*(m+d+1-a) := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨_,by omega,replica_gap u e p k⟩


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.reduce_range
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.compare_range
#print axioms LogicUnity.CrossRepo.RealizeReplica.interval
#print axioms LogicUnity.CrossRepo.RealizeReplica.below
#print axioms LogicUnity.CrossRepo.RealizeReplica.replica_gap
#print axioms LogicUnity.CrossRepo.RealizeReplica.cofinal_gaps
