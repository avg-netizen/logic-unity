import LogicUnity.CrossRepo.RoadNamesInfo
/-!
# Checking a proposed rank: by an order, or by maps

* **`order_iff`**: for a well-founded relation `Rel` (y is a step of x) a transitive relation `le` is the order of the ranks exactly if
  (1) every step goes strictly down, (2) whatever lies strictly below x lies at or below some step of x. Both are first-order statements about `Rel` and `le`.
* **`right_iff`**: a machine with one-step function δ, with a counter that only goes down. All ranks are finite, taking apart ends, the formula is always "rank of the part, plus 1"; and the proposal is right exactly if the machine, started at c₀, never stops.
  `right_upto`: it is right up to counter m if the machine makes m steps.
If configurations are words, one step of a Turing machine changes three neighbouring letters; so steps and maps here are given by finite automata (by hand, `foothills/Q/NOTE-2.md`).
-/
namespace LogicUnity.CrossRepo.RoadFootOrder
open Ordinal Order

section order
variable {α : Type} (Rel : α → α → Prop) [IsWellFounded α Rel] (le : α → α → Prop)
local notation "rk" => IsWellFounded.rank Rel

theorem rank_le_iff {x : α} {a : Ordinal.{0}} : rk x ≤ a ↔ ∀ y, Rel y x → rk y < a := by
  constructor
  · intro hx y hy; exact (IsWellFounded.rank_lt_of_rel hy).trans_le hx
  · intro H
    rw [IsWellFounded.rank_eq]
    exact Ordinal.iSup_le fun y => succ_le_of_lt (H y y.2)

theorem order_iff (tr : ∀ x y z, le x y → le y z → le x z) :
    (∀ x y, le x y ↔ rk x ≤ rk y) ↔ (∀ y x, Rel y x → ¬ le x y) ∧ ∀ z x, ¬ le x z → ∃ y, Rel y x ∧ le z y := by
  constructor
  · intro H
    refine ⟨fun y x hy => by rw [H, not_le]; exact IsWellFounded.rank_lt_of_rel hy, fun z x hz => ?_⟩
    rw [H, rank_le_iff] at hz
    push Not at hz
    obtain ⟨y, hy, hzy⟩ := hz
    exact ⟨y, hy, (H _ _).2 hzy⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ x y, le x y → rk x ≤ rk y := by
      intro x
      induction x using IsWellFounded.induction Rel with
      | _ x ih =>
        intro y hxy
        rw [rank_le_iff]
        intro z hz
        have hyz : ¬ le y z := fun hh => h1 z x hz (tr _ _ _ hxy hh)
        obtain ⟨u, hu, hzu⟩ := h2 z y hyz
        exact (ih z hz u hzu).trans_lt (IsWellFounded.rank_lt_of_rel hu)
    refine fun x y => ⟨key x y, fun hxy => ?_⟩
    by_contra hn
    obtain ⟨u, hu, hyu⟩ := h2 y x hn
    exact absurd ((key y u hyu).trans_lt (IsWellFounded.rank_lt_of_rel hu)) (not_lt.2 hxy)

end order

section machine
variable {C : Type} (δ : C → Option C) (c₀ : C)

/-- elements: a configuration (or the start mark `none`) with a counter -/
abbrev E (C : Type) := Option C × ℕ
def step : E C → Option (E C)
  | (none, m) => some (some c₀, m)
  | (some _, 0) => none
  | (some c, m + 1) => (δ c).map fun c' => (some c', m)
def Rel (y x : E C) : Prop := step δ c₀ x = some y

/-- the proposed part: at the start mark the counter goes down, elsewhere it is the step -/
def part : E C → Option (E C)
  | (none, 0) => some (some c₀, 0)
  | (none, m + 1) => some (none, m)
  | (some c, m) => step δ c₀ (some c, m)

/-- number of steps from c, at most m -/
def len : ℕ → C → ℕ
  | 0, _ => 0
  | m + 1, c => match δ c with | none => 0 | some c' => len m c' + 1
/-- the value that the proposal gives -/
def val : E C → ℕ
  | (none, m) => m + 1
  | (some c, m) => len δ m c

/-- the formula: 0 without a part, otherwise the value of the part, plus 1 -/
theorem val_part (x : E C) : val δ x = match part δ c₀ x with | none => 0 | some y => val δ y + 1 := by
  rcases x with ⟨_ | c, _ | m⟩
  · simp [part, val, len]
  · simp [part, val]
  · simp [part, step, val, len]
  · simp only [part, step, val, len]; cases δ c <;> simp [val]

def meas : E C → ℕ | (none, m) => m + 1 | (some _, m) => m
theorem rel_meas {y x : E C} (H : Rel δ c₀ y x) : meas y < meas x := by
  rcases x with ⟨_ | c, _ | m⟩ <;> simp only [Rel, step] at H
  · cases H; simp [meas]
  · cases H; simp [meas]
  · cases H
  · cases hc : δ c <;> simp [hc] at H; subst H; simp [meas]
theorem part_meas {y x : E C} (H : part δ c₀ x = some y) : meas y < meas x := by
  rcases x with ⟨_ | c, _ | m⟩
  · simp only [part] at H; cases H; simp [meas]
  · simp only [part] at H; cases H; simp [meas]
  · exact rel_meas δ c₀ H
  · exact rel_meas δ c₀ H
instance : IsWellFounded (E C) (Rel δ c₀) := ⟨Subrelation.wf (fun H => rel_meas δ c₀ H) (InvImage.wf meas Nat.lt_wfRel.wf)⟩

theorem rank_none {x : E C} (hx : step δ c₀ x = none) : IsWellFounded.rank (Rel δ c₀) x = 0 := by
  refine le_antisymm ((rank_le_iff _).2 fun y hy => ?_) zero_le
  rw [Rel, hx] at hy; cases hy
theorem rank_some {x y : E C} (hx : step δ c₀ x = some y) : IsWellFounded.rank (Rel δ c₀) x = IsWellFounded.rank (Rel δ c₀) y + 1 := by
  apply le_antisymm
  · refine (rank_le_iff _).2 fun z hz => ?_
    rw [Rel, hx] at hz; cases hz; exact lt_add_one _
  · rw [← succ_eq_add_one]; exact succ_le_of_lt (IsWellFounded.rank_lt_of_rel (r := Rel δ c₀) hx)

theorem rank_conf (m : ℕ) (c : C) : IsWellFounded.rank (Rel δ c₀) (some c, m) = len δ m c := by
  induction m generalizing c with
  | zero => rw [rank_none δ c₀ rfl]; simp [len]
  | succ m ih =>
    cases hc : δ c with
    | none => rw [rank_none δ c₀ (by simp [step, hc])]; simp [len, hc]
    | some c' => rw [rank_some δ c₀ (y := (some c', m)) (by simp [step, hc]), ih]; simp [len, hc]
theorem rank_start (m : ℕ) : IsWellFounded.rank (Rel δ c₀) (none, m) = (len δ m c₀ + 1 : ℕ) := by
  rw [rank_some δ c₀ (y := (some c₀, m)) rfl, rank_conf]; simp

/-- the proposal is right at x -/
def Right (x : E C) : Prop := IsWellFounded.rank (Rel δ c₀) x = val δ x
theorem right_conf (c : C) (m : ℕ) : Right δ c₀ (some c, m) := rank_conf δ c₀ m c
theorem right_start (m : ℕ) : Right δ c₀ (none, m) ↔ len δ m c₀ = m := by
  rw [Right, rank_start, val]; norm_cast; omega

/-- δ makes at least m steps from c -/
def Runs : ℕ → C → Prop | 0, _ => True | m + 1, c => ∃ c', δ c = some c' ∧ Runs m c'
theorem len_iff (m : ℕ) (c : C) : len δ m c = m ↔ Runs δ m c := by
  induction m generalizing c with
  | zero => simp [len, Runs]
  | succ m ih => cases hc : δ c <;> simp [len, Runs, hc, ih]
theorem right_upto (m : ℕ) : Right δ c₀ (none, m) ↔ Runs δ m c₀ := (right_start δ c₀ m).trans (len_iff δ m c₀)
theorem right_iff : (∀ x, Right δ c₀ x) ↔ ∀ m, Runs δ m c₀ := by
  constructor
  · intro H m; exact (right_upto δ c₀ m).1 (H _)
  · rintro H ⟨_ | c, m⟩
    · exact (right_upto δ c₀ m).2 (H m)
    · exact right_conf δ c₀ c m
end machine

#print axioms order_iff
#print axioms right_iff
#print axioms val_part
#print axioms part_meas
end LogicUnity.CrossRepo.RoadFootOrder
