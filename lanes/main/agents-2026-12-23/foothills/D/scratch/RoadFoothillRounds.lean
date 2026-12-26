import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic

/-!
# Growing rounds and independent questions

Toy version of one round of a count by reflection. S is a preorder of *states*, `ans X m` says that the state X answers task m, and an answer stays an answer in all larger states. A growing round
goes through the tasks 0, 1, 2, … and passes to a larger state with an answer to the present task whenever there is one. The result is `Sat`urated: a task without an answer has none in any larger
state. Later questions of such a round depend on earlier answers. Which of its results can be had by *independent* questions, asked about the first state only?

1. `sat_iff_stable`: the answered tasks do not depend on the choices of the round if and only if no state above X destroys a task that has an answer above X. Then "m has an answer above X" says it all.
2. `greedy`: in any case the questions "is there a state above X that answers all tasks of the finite set F" give a set of tasks which is maximal among those whose finite parts can all be answered
  (`greedy_fin`, `greedy_max`). No limits of states are used. So a growing round is never needed for *decisions*.
3. What it gives in addition is *one state* that answers all of them, and this needs limits of states: `Lin.no_state`: finite linear orders, or well-orders, on rational numbers, with the tasks
  "the point q is there". No task is ever destroyed, all finite sets of tasks have answers, and no well-order answers all.
4. For well-founded relations: limits exist along steps that keep the ranks of old points, or change the rank of each point finitely often (`wf_of_stable_rank`). Bounded ranks are not enough
  (`Down.bounded`, `Down.not_wf`).
5. So for well-founded relations with *conservative* steps (old points keep their ranks) one state answers everything that can be answered, if nothing is destroyed (`limits_wf`, `one_state`).
-/

namespace LogicUnity.FoothillRounds

open Set

universe u
variable {S : Type u} [Preorder S] {ans : S → ℕ → Prop}

/-- Some state above X answers m. -/
def Can (ans : S → ℕ → Prop) (X : S) (m : ℕ) : Prop := ∃ Z, X ≤ Z ∧ ans Z m
/-- Some state above X answers all tasks in F. -/
def CanAll (ans : S → ℕ → Prop) (X : S) (F : Finset ℕ) : Prop := ∃ Z, X ≤ Z ∧ ∀ m ∈ F, ans Z m
/-- What has no answer in Y has none in any larger state. -/
def Sat (ans : S → ℕ → Prop) (Y : S) : Prop := ∀ m, Can ans Y m → ans Y m
/-- Answers persist. -/
def Persist (ans : S → ℕ → Prop) : Prop := ∀ X Y m, X ≤ Y → ans X m → ans Y m
/-- Increasing sequences of states have upper bounds. -/
def Limits (S : Type u) [Preorder S] : Prop := ∀ c : ℕ → S, Monotone c → ∃ Y, ∀ m, c m ≤ Y

/-! ### 1. The growing round -/

/-- **A growing round, with limits, gives a saturated state.** -/
theorem exists_sat (hp : Persist ans) (hl : Limits S) (X : S) : ∃ Y, X ≤ Y ∧ Sat ans Y := by
  classical
  have st : ∀ (m : ℕ) (Z : S), ∃ Z', Z ≤ Z' ∧ (Can ans Z m → ans Z' m) := fun m Z => by
    by_cases h : Can ans Z m
    · obtain ⟨Z', h1, h2⟩ := h; exact ⟨Z', h1, fun _ => h2⟩
    · exact ⟨Z, le_rfl, fun g => (h g).elim⟩
  choose f h1 h2 using st
  let c : ℕ → S := fun m => Nat.rec X (fun m Z => f m Z) m
  obtain ⟨Y, hY⟩ := hl c (monotone_nat_of_le_succ fun m => h1 m (c m))
  refine ⟨Y, hY 0, fun m ⟨Z, hZ, a⟩ => hp _ _ m (hY (m + 1)) (h2 m (c m) ⟨Z, (hY m).trans hZ, a⟩)⟩

/-- **The answered tasks are independent of the choices exactly if no answerable task is ever destroyed.** -/
theorem sat_iff_stable (hp : Persist ans) (hl : Limits S) (X : S) :
    (∀ Y Y', X ≤ Y → X ≤ Y' → Sat ans Y → Sat ans Y' → ∀ m, ans Y m ↔ ans Y' m) ↔ ∀ Y, X ≤ Y → ∀ m, Can ans X m → Can ans Y m := by
  constructor
  · rintro h Y hY m ⟨Z, hZ, a⟩
    obtain ⟨Y', y1, y2⟩ := exists_sat hp hl Y
    obtain ⟨Z', z1, z2⟩ := exists_sat hp hl Z
    exact ⟨Y', y1, (h Y' Z' (hY.trans y1) (hZ.trans z1) y2 z2 m).2 (hp _ _ m z1 a)⟩
  · intro h Y Y' hY hY' s s' m
    exact ⟨fun a => s' m (h Y' hY' m ⟨Y, hY, a⟩), fun a => s m (h Y hY m ⟨Y', hY', a⟩)⟩

/-- Then one independent question for each task gives the result of the round. -/
theorem sat_eq_can {X Y : S} (h : ∀ Y, X ≤ Y → ∀ m, Can ans X m → Can ans Y m) (hY : X ≤ Y) (s : Sat ans Y) (m : ℕ) : ans Y m ↔ Can ans X m :=
  ⟨fun a => ⟨Y, hY, a⟩, fun a => s m (h Y hY m a)⟩

/-! ### 2. Independent questions about finite sets of tasks -/

section greedy
open Classical in
/-- The tasks below m that are taken, for given answers N to the questions about finite sets. -/
noncomputable def taken (N : Finset ℕ → Prop) : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 => if N (insert m (taken N m)) then insert m (taken N m) else taken N m
/-- The greedy set of tasks. -/
def greedy (N : Finset ℕ → Prop) : Set ℕ := {m | N (insert m (taken N m))}

variable {N : Finset ℕ → Prop}
theorem taken_mono : Monotone (taken N) := monotone_nat_of_le_succ fun m => by
  classical
  rw [taken]; split_ifs
  · exact Finset.subset_insert _ _
  · exact le_rfl
theorem taken_ok (h0 : N ∅) : ∀ m, N (taken N m)
  | 0 => h0
  | m + 1 => by
    classical
    rw [taken]; split_ifs with h
    · exact h
    · exact taken_ok h0 m
theorem mem_taken {i : ℕ} : ∀ m, i ∈ taken N m ↔ i < m ∧ i ∈ greedy N
  | 0 => by simp [taken]
  | m + 1 => by
    classical
    rw [taken]; split_ifs with h
    · rw [Finset.mem_insert, mem_taken m, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨.inr rfl, h⟩
        · exact ⟨.inl a, b⟩
      · rintro ⟨a | rfl, b⟩
        · exact .inr ⟨a, b⟩
        · exact .inl rfl
    · rw [mem_taken m, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · exact fun ⟨a, b⟩ => ⟨.inl a, b⟩
      · rintro ⟨a | rfl, b⟩
        · exact ⟨a, b⟩
        · exact (h b).elim
/-- **All finite parts of the greedy set can be answered at once.** -/
theorem greedy_fin (h0 : N ∅) (hm : ∀ F G : Finset ℕ, F ⊆ G → N G → N F) (F : Finset ℕ) (hF : ∀ m ∈ F, m ∈ greedy N) : N F :=
  hm _ (taken N (F.sup id + 1)) (fun m hF' => (mem_taken _).2 ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hF'), hF m hF'⟩) (taken_ok h0 _)
/-- **The greedy set is maximal**: a task outside cannot be answered together with a certain finite part. -/
theorem greedy_max (m : ℕ) (h : m ∉ greedy N) : ∃ F : Finset ℕ, (∀ i ∈ F, i ∈ greedy N) ∧ ¬ N (insert m F) := ⟨taken N m, fun _ hi => ((mem_taken m).1 hi).2, h⟩
end greedy

/-- **Decisions need no growing states**, and no limits: a maximal set of tasks all of whose finite parts have an answer above X. -/
theorem decisions (X : S) : ∃ G : Set ℕ, (∀ F : Finset ℕ, (∀ m ∈ F, m ∈ G) → CanAll ans X F) ∧ ∀ m ∉ G, ∃ F : Finset ℕ, (∀ i ∈ F, i ∈ G) ∧ ¬ CanAll ans X (insert m F) :=
  ⟨greedy (CanAll ans X), greedy_fin ⟨X, le_rfl, by simp⟩ fun F G h ⟨Z, h1, h2⟩ => ⟨Z, h1, fun m hm => h2 m (h hm)⟩, greedy_max⟩

/-- If the answered tasks of a state decide which further tasks have an answer, the saturated states answer exactly such maximal sets. -/
theorem sat_max {X Y : S} (hd : ∀ m, (∀ F : Finset ℕ, (∀ i ∈ F, ans Y i) → CanAll ans X (insert m F)) → Can ans Y m) (s : Sat ans Y) (m : ℕ) (h : ¬ ans Y m) :
    ∃ F : Finset ℕ, (∀ i ∈ F, ans Y i) ∧ ¬ CanAll ans X (insert m F) := by
  by_contra c
  push Not at c
  exact h (s m (hd m c))

/-! ### 3. One state for all answers needs a law on limits -/
namespace Lin

/-- Sets of rational numbers that are well-ordered. -/
def W : Type := {A : Set ℚ // A.IsWF}
instance : Preorder W := Preorder.lift Subtype.val
/-- Task m: the rational number with the number m is there. -/
def an (X : W) (m : ℕ) : Prop := ∀ q : ℚ, Encodable.encode q = m → q ∈ X.1

theorem persist : Persist an := fun _ _ _ h a q hq => h (a q hq)
/-- All finite sets of tasks can be answered above each state; so nothing is ever destroyed. -/
theorem can_all (X : W) (F : Finset ℕ) : CanAll an X F := by
  have hf : {q : ℚ | Encodable.encode q ∈ F}.Finite := F.finite_toSet.preimage Encodable.encode_injective.injOn
  refine ⟨⟨X.1 ∪ {q | Encodable.encode q ∈ F}, X.2.union hf.isWF⟩, subset_union_left, fun m hm q hq => .inr ?_⟩
  show Encodable.encode q ∈ F
  rwa [hq]
theorem stable (X Y : W) (m : ℕ) (_ : Can an X m) : Can an Y m := by
  obtain ⟨Z, h1, h2⟩ := can_all Y {m}; exact ⟨Z, h1, h2 m (by simp)⟩
/-- **No state answers all tasks**, though they are independent. -/
theorem no_state (Y : W) : ∃ m, ¬ an Y m := by
  by_contra c
  push Not at c
  have hu : Y.1 = univ := eq_univ_of_forall fun q => c _ q rfl
  have h : (univ : Set ℚ).IsWF := hu ▸ Y.2
  have ne : (univ : Set ℚ).Nonempty := ⟨0, mem_univ _⟩
  exact h.not_lt_min ne (mem_univ (h.min ne - 1)) (by linarith)
theorem no_limits : ¬ Limits W := fun h => by
  obtain ⟨Y, -, hY⟩ := exists_sat persist h (⟨∅, isWF_empty⟩ : W)
  obtain ⟨m, hm⟩ := no_state Y
  exact hm (hY m (stable Y Y m (by obtain ⟨Z, h1, h2⟩ := can_all Y {m}; exact ⟨Z, h1, h2 m (by simp)⟩)))
end Lin

/-! ### 4. Limits of well-founded relations -/
section wf
variable {α : Type u} {r : ℕ → α → α → Prop}

/-- The rank of a point. -/
noncomputable def rk {q : α → α → Prop} (h : WellFounded q) (x : α) : Ordinal.{u} := haveI : IsWellFounded α q := ⟨h⟩; IsWellFounded.rank q x
theorem rk_lt {q : α → α → Prop} (h : WellFounded q) {x y : α} (a : q x y) : rk h x < rk h y := haveI : IsWellFounded α q := ⟨h⟩; IsWellFounded.rank_lt_of_rel a
theorem rk_le {q : α → α → Prop} (h : WellFounded q) {x : α} {o : Ordinal.{u}} (a : ∀ y, q y x → rk h y < o) : rk h x ≤ o := by
  haveI : IsWellFounded α q := ⟨h⟩
  show IsWellFounded.rank q x ≤ o
  rw [IsWellFounded.rank_eq]
  exact Ordinal.iSup_le fun y => Order.succ_le_of_lt (a y.1 y.2)

/-- **If each point changes its rank finitely often, the union is well-founded.** In particular if new points never raise the rank of an old one. -/
theorem wf_of_stable_rank (hm : ∀ m n x y, m ≤ n → r m x y → r n x y) (hw : ∀ m, WellFounded (r m)) (hs : ∀ x, ∃ m, ∀ n, m ≤ n → rk (hw n) x = rk (hw m) x) :
    WellFounded fun x y => ∃ m, r m x y := by
  choose e he using hs
  refine Subrelation.wf (r := InvImage (· < ·) fun x => rk (hw (e x)) x) (fun {x y} ⟨m, h⟩ => ?_) (InvImage.wf _ Ordinal.lt_wf)
  obtain ⟨n, n1, n2, n3⟩ : ∃ n, m ≤ n ∧ e x ≤ n ∧ e y ≤ n := ⟨max m (max (e x) (e y)), by simp, by simp, by simp⟩
  show rk (hw (e x)) x < rk (hw (e y)) y
  rw [← he x n n2, ← he y n n3]
  exact rk_lt (hw n) (hm m n x y n1 h)

/-- **Exact form**: the union is well-founded iff one function into the ordinals is strictly increasing for all stages. -/
theorem wf_iff_common : (WellFounded fun x y => ∃ m, r m x y) ↔ ∃ g : α → Ordinal.{u}, ∀ m x y, r m x y → g x < g y :=
  ⟨fun h => ⟨rk h, fun m _ _ hr => rk_lt h ⟨m, hr⟩⟩, fun ⟨g, hg⟩ => Subrelation.wf (fun {_ _} ⟨m, h⟩ => hg m _ _ h) (InvImage.wf g Ordinal.lt_wf)⟩
end wf

/-! ### 5. Conservative steps -/
section cons
variable (α : Type u)

/-- A state: a set of points with a well-founded relation on it. -/
structure Wf where
  A : Set α
  r : α → α → Prop
  dom : ∀ x y, r x y → x ∈ A ∧ y ∈ A
  wf : WellFounded r

variable {α}
theorem rk_le_of {q : α → α → Prop} (h : WellFounded q) (g : α → Ordinal.{u}) (hg : ∀ x y, q x y → g x < g y) (x : α) : rk h x ≤ g x :=
  h.induction (C := fun x => rk h x ≤ g x) x fun x ih => rk_le h fun y hy => (ih y hy).trans_lt (hg y x hy)

/-- `X ≤ Y`: Y has more points, the same relation between points of X, and **each point of X keeps its rank**. -/
instance : Preorder (Wf α) where
  le X Y := X.A ⊆ Y.A ∧ (∀ x ∈ X.A, ∀ y ∈ X.A, X.r x y ↔ Y.r x y) ∧ ∀ x ∈ X.A, rk Y.wf x = rk X.wf x
  le_refl X := ⟨subset_rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  le_trans X Y Z h g := ⟨h.1.trans g.1, fun x hx y hy => (h.2.1 x hx y hy).trans (g.2.1 x (h.1 hx) y (h.1 hy)), fun x hx => (g.2.2 x (h.1 hx)).trans (h.2.2 x hx)⟩

/-- **With conservative steps, limits exist.** -/
theorem limits_wf : Limits (Wf α) := fun c hc => by
  classical
  let g : α → Ordinal.{u} := fun x => if h : ∃ m, x ∈ (c m).A then rk (c h.choose).wf x else 0
  have hg : ∀ m, ∀ x ∈ (c m).A, g x = rk (c m).wf x := fun m x hx => by
    have h : ∃ m, x ∈ (c m).A := ⟨m, hx⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    rcases le_total h.choose m with a | a
    · exact ((hc a).2.2 x h.choose_spec).symm
    · exact (hc a).2.2 x hx
  have up : ∀ x y, (∃ m, (c m).r x y) → g x < g y := fun x y ⟨m, h⟩ => by
    rw [hg m x ((c m).dom x y h).1, hg m y ((c m).dom x y h).2]; exact rk_lt _ h
  let Y : Wf α := ⟨{x | ∃ m, x ∈ (c m).A}, fun x y => ∃ m, (c m).r x y, fun x y ⟨m, h⟩ => ⟨⟨m, ((c m).dom x y h).1⟩, ⟨m, ((c m).dom x y h).2⟩⟩, Subrelation.wf (fun {x y} h => up x y h) (InvImage.wf g Ordinal.lt_wf)⟩
  refine ⟨Y, fun m => ⟨fun x hx => ⟨m, hx⟩, fun x hx y hy => ⟨fun h => ⟨m, h⟩, fun ⟨n, h⟩ => ?_⟩, fun x hx => ?_⟩⟩
  · rcases le_total m n with a | a
    · exact ((hc a).2.1 x hx y hy).2 h
    · exact ((hc a).2.1 x ((c n).dom x y h).1 y ((c n).dom x y h).2).1 h
  · refine le_antisymm ((rk_le_of Y.wf g up x).trans (hg m x hx).le) ?_
    exact rk_le_of (c m).wf (rk Y.wf) (fun a b h => rk_lt Y.wf ⟨m, h⟩) x

/-- **One state for all answers.** If every task that has an answer above X keeps a conservative answer, one well-founded state above X answers all of them. -/
theorem one_state {ans : Wf α → ℕ → Prop} (hp : Persist ans) (X : Wf α) (h : ∀ Y, X ≤ Y → ∀ m, Can ans X m → Can ans Y m) : ∃ Y, X ≤ Y ∧ ∀ m, ans Y m ↔ Can ans X m := by
  obtain ⟨Y, h1, h2⟩ := exists_sat hp limits_wf X
  exact ⟨Y, h1, sat_eq_can h h1 h2⟩
end cons

namespace Down
/-- Stage m: the numbers up to m, in reversed order. -/
def r (m x y : ℕ) : Prop := y < x ∧ x ≤ m
theorem mono (m n x y : ℕ) (h : m ≤ n) (a : r m x y) : r n x y := ⟨a.1, a.2.trans h⟩
theorem lt_of {m x y : ℕ} (h : r m x y) : m - x < m - y := by have := h.1; have := h.2; omega
theorem wf (m : ℕ) : WellFounded (r m) := Subrelation.wf (fun {_ _} h => lt_of h) (InvImage.wf (fun x => m - x) Nat.lt_wfRel.wf)
/-- All ranks at all stages are finite. -/
theorem bounded (m x : ℕ) : rk (wf m) x < Ordinal.omega0 := by
  have h : ∀ x, rk (wf m) x ≤ ((m - x : ℕ) : Ordinal) := fun x => (wf m).induction (C := fun x => rk (wf m) x ≤ ((m - x : ℕ) : Ordinal)) x fun x ih =>
    rk_le _ fun y hy => (ih y hy).trans_lt (by exact_mod_cast lt_of hy)
  exact (h x).trans_lt (Ordinal.natCast_lt_omega0 _)
/-- **Yet the union is not well-founded.** -/
theorem not_wf : ¬ WellFounded fun x y => ∃ m, r m x y := fun h => by
  obtain ⟨x, -, hx⟩ := h.has_min univ ⟨0, mem_univ _⟩
  exact hx (x + 1) (mem_univ _) ⟨x + 1, Nat.lt_succ_self x, le_rfl⟩
end Down

#print axioms sat_iff_stable
#print axioms decisions
#print axioms Lin.no_limits
#print axioms wf_of_stable_rank
#print axioms Down.bounded
#print axioms one_state
end LogicUnity.FoothillRounds
