import LogicUnity.TrackC.ProofsBitMoments

/-! An exact signed histogram for checking many bit moments at once. A false mask
bit sums the two branches. A true mask bit selects the right branch. -/

namespace LogicUnity.Lanes.AstraC5

open LogicUnity.TrackC

inductive Histogram where
  | empty
  | node (weight : ℤ) (left right : Histogram)
  deriving DecidableEq

namespace Histogram

def top : Histogram → ℤ
  | .empty => 0
  | .node z _ _ => z

def left : Histogram → Histogram
  | .empty => .empty
  | .node _ l _ => l

def right : Histogram → Histogram
  | .empty => .empty
  | .node _ _ r => r

def query (t : Histogram) : List Bool → ℤ
  | [] => t.top
  | true :: m => query t.right m
  | false :: m => query t.left m + query t.right m

@[simp] theorem query_empty (m : List Bool) : query .empty m = 0 := by
  induction m with
  | nil => rfl
  | cons b m ih => cases b <;> simp [query, left, right, ih]

def insert (t : Histogram) (z : ℤ) : List Bool → Histogram
  | [] => .node (t.top + z) t.left t.right
  | true :: w => .node t.top t.left (insert t.right z w)
  | false :: w => .node t.top (insert t.left z w) t.right

theorem query_insert (t : Histogram) (z : ℤ) (w m : List Bool) :
    query (insert t z w) m = query t m + if fitsB m w then z else 0 := by
  induction w generalizing t m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m => cases b <;> simp [insert, query, left, right, fitsB]
  | cons b w ih =>
    cases m with
    | nil => cases b <;> simp [insert, query, top, fitsB]
    | cons c m =>
      cases b <;> cases c <;>
        simp [insert, query, left, right, fitsB, ih, add_assoc, add_comm, add_left_comm]

def merge : Histogram → Histogram → Histogram
  | .empty, u => u
  | t@(.node ..), .empty => t
  | .node z l r, .node z' l' r' => .node (z + z') (merge l l') (merge r r')

theorem query_merge (t u : Histogram) (m : List Bool) :
    query (merge t u) m = query t m + query u m := by
  induction m generalizing t u with
  | nil => cases t <;> cases u <;> simp [merge, query, top]
  | cons b m ih =>
    cases t <;> cases u <;> simp only [merge, query_empty, zero_add, add_zero]
    cases b <;> simp [query, left, right, ih, add_assoc, add_left_comm]

def tally : List MomentEdge → Histogram
  | [] => .empty
  | e :: es => (((tally es).insert (-(e.weight : ℤ)) e.dst).insert e.weight e.src)

theorem query_tally (es : List MomentEdge) (m : List Bool) :
    query (tally es) m = (moment es MomentEdge.src m : ℤ) - moment es MomentEdge.dst m := by
  induction es with
  | nil => simp [tally, moment]
  | cons e es ih =>
    simp only [tally, query_insert, ih, moment, List.map_cons, List.sum_cons]
    split_ifs <;> push_cast <;> omega

def check (k d : ℕ) (t : Histogram) : Bool :=
  match k, d with
  | 0, _ => t.top == 0
  | n+1, 0 => check n 0 (merge t.left t.right)
  | n+1, s+1 => check n (s+1) (merge t.left t.right) && check n s t.right

theorem check_sound {k d : ℕ} {t : Histogram} (h : check k d t = true)
    (m : List Bool) (hlen : m.length = k) (hc : m.count true ≤ d) : query t m = 0 := by
  induction k generalizing d t m with
  | zero =>
    have hm : m = [] := List.length_eq_zero_iff.mp hlen
    subst m
    exact beq_iff_eq.mp h
  | succ n ih =>
    cases m with
    | nil => simp at hlen
    | cons b m =>
      have hm : m.length = n := by simpa using hlen
      cases d with
      | zero =>
        cases b with
        | false => exact (query_merge _ _ _).symm.trans (ih h m hm (by simpa using hc))
        | true => simp at hc
      | succ s =>
        obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        cases b with
        | false => exact (query_merge _ _ _).symm.trans (ih hl m hm (by simpa using hc))
        | true => exact ih hr m hm (by simpa using hc)

theorem length_of_mem_allMasks {k : ℕ} {m : List Bool} (h : m ∈ allMasks k) :
    m.length = k := by
  induction k generalizing m with
  | zero => simpa [allMasks] using h
  | succ k ih =>
    simp only [allMasks, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih hw]

theorem balanced_of_check {es : List MomentEdge} {k d : ℕ}
    (h : check k d (tally es) = true) (m : List Bool) (hm : m ∈ allMasks k)
    (hc : m.count true ≤ d) : moment es MomentEdge.src m = moment es MomentEdge.dst m := by
  have he := check_sound h m (length_of_mem_allMasks hm) hc
  rw [query_tally] at he
  omega

end Histogram
end LogicUnity.Lanes.AstraC5

#print axioms LogicUnity.Lanes.AstraC5.Histogram.balanced_of_check
