import Complete

/-!
# Quantifiers over fixed points

Statements "there are points `x` such that `Ψ`", where all quantifiers of `Ψ` run through fixed points
`g = ω ^ g` and the basic parts compare plain terms. `agree`: whether a comparison of terms in fixed
points holds depends only on their order. `complete_gen`: the list `Base` with four axioms that say
"the fixed points are ordered like the natural numbers" proves every such statement that is true
below `ε_ ω`.
-/

set_option linter.unusedSectionVars false

universe u u'

namespace LogicUnity.CrossRepo.RoadFoothillsGenerators

open Ordinal RoadFoothillsCalculus RoadFoothillsEntries RoadFoothillsComplete

/-! ### Fixed points are indiscernible -/

section agree
open Classical
variable {N : Type u} [Base N] {N' : Type u'} [Base N']

/-- Fixed points may be moved to any places in the same order. -/
theorem canonical (φ : Form) (w : ℕ → N) (hw : ∀ i, Base.e (w i) = w i) (S : Finset ℕ)
    (hS : ∀ j, ∃ i ∈ S, w j = w i) (r : ℕ → ℕ) (hr : ∀ i j, w i ≤ w j ↔ r i ≤ r j) :
    φ.True w ↔ φ.Ord fun i => ε_ (ω * ((r i + 1 : ℕ) : Ordinal.{0})) := by
  set F : Finset N := insert 0 (φ.parts w ∪ S.image w) with hF
  have hwF : ∀ i, w i ∈ F := fun i => by
    obtain ⟨j, hj, h⟩ := hS i
    rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  obtain ⟨E, -, hE⟩ := picture F (Finset.mem_insert_self _ _)
  let k : N → ℕ := fun g => (S.filter fun i => w i ≤ g).sup fun i => r i + 1
  let c : N → ℕ := fun g => if ∃ i, w i = g then 0 else 1 + (E.filter (· < g)).card
  have kw : ∀ i, k (w i) = r i + 1 := fun i => by
    refine le_antisymm (Finset.sup_le fun j hj => ?_) ?_
    · exact Nat.succ_le_succ ((hr j i).1 (Finset.mem_filter.1 hj).2)
    · obtain ⟨j, hj, h⟩ := hS i
      have h1 : r i ≤ r j := (hr i j).1 h.le
      exact (Nat.succ_le_succ h1).trans (Finset.le_sup (f := fun i => r i + 1)
        (Finset.mem_filter.2 ⟨hj, h.ge⟩))
  have km : ∀ {g g' : N}, g ≤ g' → k g ≤ k g' := fun {g g'} h => Finset.sup_mono fun i hi =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.trans h⟩
  obtain ⟨ν, -, h2, h3, h4, h5, h6⟩ := hE (fun g => ω * (k g : Ordinal.{0}) + (c g : Ordinal.{0})) (by
    intro g hg g' _ _ _ hlt
    rcases eq_or_lt_of_le (km hlt.le) with h | h
    · rw [h]
      refine (add_lt_add_iff_left _).2 (Nat.cast_lt.2 ?_)
      have h1 : ¬ ∃ i, w i = g' := by
        rintro ⟨i, rfl⟩
        rw [kw] at h
        have h7 : k g ≤ r i := by
          refine Finset.sup_le fun j hj => ?_
          have h8 := (Finset.mem_filter.1 hj).2.trans_lt hlt
          exact not_le.1 fun h9 => not_le.2 h8 ((hr i j).2 h9)
        omega
      have h7 : c g' = 1 + (E.filter (· < g')).card := if_neg h1
      rw [h7]
      by_cases h8 : ∃ i, w i = g
      · have : c g = 0 := if_pos h8
        omega
      · have h9 : c g = 1 + (E.filter (· < g)).card := if_neg h8
        have : (E.filter (· < g)).card < (E.filter (· < g')).card := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
            ⟨g, Finset.mem_filter.2 ⟨hg, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1,
            (Finset.mem_filter.1 hq).2.trans hlt⟩
        omega
    · calc ω * (k g : Ordinal.{0}) + (c g : Ordinal.{0}) < ω * (k g : Ordinal.{0}) + ω :=
            (add_lt_add_iff_left _).2 (natCast_lt_omega0 _)
        _ = ω * ((k g + 1 : ℕ) : Ordinal.{0}) := by rw [Nat.cast_succ, mul_add, mul_one]
        _ ≤ ω * (k g' : Ordinal.{0}) := mul_le_mul_right (by exact_mod_cast h) _
        _ ≤ _ := le_add_of_nonneg_right zero_le)
  refine (copy_iff F ν h2 h3 h4 h5 w _ (fun i _ => ?_) φ fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)).symm
  rw [h6 _ (hwF i) (hw i), kw]
  have : c (w i) = 0 := if_pos ⟨i, rfl⟩
  rw [this, Nat.cast_zero, add_zero]

/-- **Comparisons of terms in fixed points depend only on their order**, in all structures with the
list. -/
theorem agree (φ : Form) (w : ℕ → N) (hw : ∀ i, Base.e (w i) = w i) (w' : ℕ → N')
    (hw' : ∀ i, Base.e (w' i) = w' i) (S : Finset ℕ)
    (hS : ∀ j, ∃ i ∈ S, w j = w i ∧ w' j = w' i) (h : ∀ i j, w i ≤ w j ↔ w' i ≤ w' j) :
    φ.True w ↔ φ.True w' := by
  let r : ℕ → ℕ := fun i => ((S.image w).filter (· < w i)).card
  have hr : ∀ i j, w i ≤ w j ↔ r i ≤ r j := by
    intro i j
    constructor
    · intro h1
      exact Finset.card_le_card fun q hq =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans_le h1⟩
    · intro h1
      by_contra h2
      have h2 := not_le.1 h2
      refine absurd h1 (not_le.2 (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
          ⟨w j, Finset.mem_filter.2 ⟨?_, h2⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)))
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans h2⟩
      · obtain ⟨k, hk, h3, -⟩ := hS j
        rw [h3]; exact Finset.mem_image_of_mem _ hk
  exact (canonical φ w hw S (fun j => (hS j).imp fun _ h => ⟨h.1, h.2.1⟩) r hr).trans
    (canonical φ w' hw' S (fun j => (hS j).imp fun _ h => ⟨h.1, h.2.2⟩) r
      fun i j => (h i j).symm.trans (hr i j)).symm

end agree

/-! ### Fixed points ordered like the natural numbers -/

/-- The list with fixed points, and four axioms: there is a first fixed point, every fixed point has
a next one, and every fixed point but the first is the next one of another. -/
class Omega (N : Type*) extends Base N where
  first : N
  next : N → N
  first_fix : e first = first ∧ ∀ g : N, e g = g → first ≤ g
  next_fix : ∀ g : N, e g = g → e (next g) = next g ∧ g < next g
  next_le : ∀ g h : N, e g = g → e h = h → g < h → next g ≤ h
  prev : ∀ g : N, e g = g → first < g → ∃ h : N, e h = h ∧ next h = g

section steps
variable {N : Type u} [Omega N]

/-- The `n`-th fixed point after `g`. -/
def nx (n : ℕ) (g : N) : N := Omega.next^[n] g

/-- `g` is a fixed point. -/
def Fix (g : N) : Prop := Base.e g = g

theorem nx_fix (n : ℕ) {g : N} (h : Fix g) : Fix (nx n g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [nx, Function.iterate_succ_apply']; exact (Omega.next_fix _ ih).1

theorem nx_succ (n : ℕ) (g : N) : nx (n + 1) g = Omega.next (nx n g) :=
  Function.iterate_succ_apply' _ _ _

theorem nx_add (n m : ℕ) (g : N) : nx (n + m) g = nx n (nx m g) := Function.iterate_add_apply _ _ _ _

theorem next_lt {g h : N} (hg : Fix g) (hh : Fix h) (k : g < h) :
    Omega.next g < Omega.next h :=
  (Omega.next_le g h hg hh k).trans_lt (Omega.next_fix h hh).2

theorem nx_lt (n : ℕ) {g h : N} (hg : Fix g) (hh : Fix h) (k : g < h) : nx n g < nx n h := by
  induction n with
  | zero => exact k
  | succ n ih => rw [nx_succ, nx_succ]; exact next_lt (nx_fix n hg) (nx_fix n hh) ih

theorem nx_le_iff (n : ℕ) {g h : N} (hg : Fix g) (hh : Fix h) : nx n g ≤ nx n h ↔ g ≤ h := by
  constructor
  · intro k; exact not_lt.1 fun k' => absurd k (not_le.2 (nx_lt n hh hg k'))
  · intro k
    rcases eq_or_lt_of_le k with rfl | k
    · exact le_rfl
    · exact (nx_lt n hg hh k).le

theorem lt_nx {n : ℕ} (hn : 0 < n) {g : N} (hg : Fix g) : g < nx n g := by
  induction n with
  | zero => exact absurd hn (lt_irrefl _)
  | succ n ih =>
    rw [nx_succ]
    refine lt_of_le_of_lt ?_ (Omega.next_fix _ (nx_fix n hg)).2
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact le_rfl
    · exact (ih h).le

theorem nx_mono {n m : ℕ} (h : n ≤ m) {g : N} (hg : Fix g) : nx n g ≤ nx m g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_add]
  · rw [nx_add]; exact (lt_nx hk (nx_fix n hg)).le

theorem nx_index {n m : ℕ} {g : N} (hg : Fix g) : nx n g ≤ nx m g ↔ n ≤ m := by
  refine ⟨fun h => not_lt.1 fun k => ?_, fun h => nx_mono h hg⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j, 0 < j ∧ n = j + m := ⟨n - m, by omega, by omega⟩
  rw [nx_add] at h
  exact absurd (lt_nx hj (nx_fix m hg)) (not_lt.2 h)

theorem between {K : ℕ} {g a : N} (hg : Fix g) (ha : Fix a) (h : g ≤ a) (h' : a < nx K g) :
    ∃ m < K, a = nx m g := by
  induction K with
  | zero => exact absurd h' (not_lt.2 h)
  | succ K ih =>
    rcases lt_or_ge a (nx K g) with k | k
    · obtain ⟨m, hm, e⟩ := ih k; exact ⟨m, by omega, e⟩
    · refine ⟨K, by omega, (eq_of_le_of_not_lt k fun k => ?_).symm⟩
      rw [nx_succ] at h'
      exact absurd h' (not_lt.2 (Omega.next_le _ _ (nx_fix K hg) ha k))

theorem reach (m : ℕ) : ∀ {b : N}, Fix b → nx m Omega.first ≤ b → ∃ a, Fix a ∧ nx m a = b := by
  have hf : Fix (Omega.first : N) := Omega.first_fix.1
  induction m with
  | zero => intro b hb _; exact ⟨b, hb, rfl⟩
  | succ m ih =>
    intro b hb h
    obtain ⟨c, hc, rfl⟩ := Omega.prev b hb ((lt_nx (Nat.succ_pos m) hf).trans_le h)
    rw [nx_succ] at h
    have h1 : nx m Omega.first ≤ c :=
      not_lt.1 fun k => absurd h (not_le.2 (next_lt hc (nx_fix m hf) k))
    obtain ⟨a, ha, rfl⟩ := ih hc h1
    exact ⟨a, ha, nx_succ m a⟩

/-- Two shifted points are compared by shifting one. -/
theorem nx_cmp (n m : ℕ) {x y : N} (hx : Fix x) (hy : Fix y) :
    nx n x ≤ nx m y ↔ if m ≤ n then nx (n - m) x ≤ y else ¬ nx (m - n + 1) y ≤ x := by
  split_ifs with h
  · conv_lhs => rw [show n = m + (n - m) by omega, nx_add]
    exact nx_le_iff m (nx_fix _ hx) hy
  · conv_lhs => rw [show m = n + (m - n) by omega, nx_add]
    rw [nx_le_iff n hx (nx_fix _ hy), nx_succ, not_le]
    constructor
    · intro k; exact k.trans_lt (Omega.next_fix _ (nx_fix _ hy)).2
    · intro k
      exact not_lt.1 fun k' => absurd k (not_lt.2 (Omega.next_le _ _ (nx_fix _ hy) hx k'))

end steps

/-! ### The game -/

section game
variable {N : Type u} [Omega N] {N' : Type u'} [Omega N']

/-- The same order and the same distances, as far as distances up to `K` can be seen. -/
def Near (K : ℕ) (w : ℕ → N) (w' : ℕ → N') : Prop :=
  ∀ i j n, n ≤ K → (nx n (w i) ≤ w j ↔ nx n (w' i) ≤ w' j)

theorem Near.symm {K : ℕ} {w : ℕ → N} {w' : ℕ → N'} (h : Near K w w') : Near K w' w :=
  fun i j n hn => (h i j n hn).symm

theorem Near.mono {K K' : ℕ} {w : ℕ → N} {w' : ℕ → N'} (h : Near K w w') (hK : K' ≤ K) :
    Near K' w w' := fun i j n hn => h i j n (hn.trans hK)

theorem Near.cmp {K : ℕ} {w : ℕ → N} {w' : ℕ → N'} (hw : ∀ i, Fix (w i)) (hw' : ∀ i, Fix (w' i))
    (hK : 1 ≤ K) (h : Near (2 * K) w w') {n m : ℕ} (hn : n ≤ K) (hm : m ≤ K) (i j : ℕ) :
    nx n (w i) ≤ nx m (w j) ↔ nx n (w' i) ≤ nx m (w' j) := by
  rw [nx_cmp n m (hw i) (hw j), nx_cmp n m (hw' i) (hw' j)]
  split_ifs with k
  · exact h i j _ (by omega)
  · exact not_congr (h j i _ (by omega))

/-- One move. -/
theorem move {K : ℕ} (hK : 1 ≤ K) {w : ℕ → N} {w' : ℕ → N'} (hw : ∀ i, Fix (w i))
    (hw' : ∀ i, Fix (w' i)) (S : Finset ℕ) (hS : ∀ j, ∃ i ∈ S, w j = w i ∧ w' j = w' i) (i0 : ℕ)
    (h0 : w i0 = Omega.first) (h0' : w' i0 = Omega.first) (h : Near (2 * K) w w') {a : N}
    (ha : Fix a) : ∃ a', Fix a' ∧ ∀ j n, n ≤ K → (nx n a ≤ w j ↔ nx n a' ≤ w' j) ∧
      (nx n (w j) ≤ a ↔ nx n (w' j) ≤ a') := by
  classical
  by_cases c1 : ∃ i m, m ≤ K ∧ a = nx m (w i)
  · obtain ⟨i, m, hm, rfl⟩ := c1
    refine ⟨nx m (w' i), nx_fix m (hw' i), fun j n hn => ⟨?_, h.cmp hw hw' hK hn hm j i⟩⟩
    rw [← nx_add, ← nx_add]; exact h i j _ (by omega)
  by_cases c2 : ∃ i m, m ≤ K ∧ nx m a = w i
  · obtain ⟨i, m, hm, e⟩ := c2
    have h1 : nx m (w i0) ≤ w i := by
      rw [← e, nx_le_iff m (hw i0) ha, h0]; exact Omega.first_fix.2 a ha
    have h2 := (h i0 i m (by omega)).1 h1
    rw [h0'] at h2
    obtain ⟨a', ha', e'⟩ := reach m (hw' i) h2
    refine ⟨a', ha', fun j n hn => ⟨?_, ?_⟩⟩
    · rw [← nx_le_iff m (nx_fix n ha) (hw j), ← nx_le_iff m (nx_fix n ha') (hw' j), ← nx_add,
        ← nx_add, Nat.add_comm m n, nx_add, nx_add, e, e']
      exact h.cmp hw hw' hK hn hm i j
    · rw [← nx_le_iff m (nx_fix n (hw j)) ha, ← nx_le_iff m (nx_fix n (hw' j)) ha', ← nx_add,
        ← nx_add, e, e']
      exact h j i _ (by omega)
  -- `a` is far from all
  have far1 : ∀ i, w i ≤ a → nx K (w i) ≤ a := fun i hi => not_lt.1 fun k => by
    obtain ⟨m, hm, e⟩ := between (hw i) ha hi k
    exact c1 ⟨i, m, hm.le, e⟩
  have far2 : ∀ i, a ≤ w i → nx K a ≤ w i := fun i hi => not_lt.1 fun k => by
    obtain ⟨m, hm, e⟩ := between ha (hw i) hi k
    exact c2 ⟨i, m, hm.le, e.symm⟩
  obtain ⟨s0, hs0, e0, -⟩ := hS i0
  obtain ⟨i, hi, hmax⟩ := (S.filter fun i => w i ≤ a).exists_max_image w
    ⟨s0, Finset.mem_filter.2 ⟨hs0, by rw [← e0, h0]; exact Omega.first_fix.2 a ha⟩⟩
  have hia := (Finset.mem_filter.1 hi).2
  have hmax' : ∀ j, w j ≤ a → w j ≤ w i := fun j hj => by
    obtain ⟨k, hk, e, -⟩ := hS j
    rw [e] at hj ⊢; exact hmax k (Finset.mem_filter.2 ⟨hk, hj⟩)
  have hlt : w i < a := (lt_nx hK (hw i)).trans_le (far1 i hia)
  refine ⟨nx K (w' i), nx_fix K (hw' i), fun j n hn => ?_⟩
  rcases le_or_gt (w j) a with hj | hj
  · have h1 := hmax' j hj
    have h2 : w' j ≤ w' i := (h j i 0 (by omega)).1 h1
    refine ⟨iff_of_false (not_le.2 ?_) (not_le.2 ?_), iff_of_true ?_ ?_⟩
    · exact (h1.trans_lt hlt).trans_le (nx_mono (Nat.zero_le n) ha)
    · exact (h2.trans_lt (lt_nx hK (hw' i))).trans_le
        (nx_mono (Nat.zero_le n) (nx_fix K (hw' i)))
    · exact (((nx_le_iff n (hw j) (hw i)).2 h1).trans (nx_mono hn (hw i))).trans (far1 i hia)
    · exact ((nx_le_iff n (hw' j) (hw' i)).2 h2).trans (nx_mono hn (hw' i))
  · have h1 : nx (2 * K) (w i) ≤ w j := by
      rw [two_mul, nx_add]
      exact ((nx_le_iff K (nx_fix K (hw i)) ha).2 (far1 i hia)).trans (far2 j hj.le)
    have h2 := (h i j _ le_rfl).1 h1
    rw [two_mul, nx_add] at h2
    refine ⟨iff_of_true ((nx_mono hn ha).trans (far2 j hj.le))
      ((nx_mono hn (nx_fix K (hw' i))).trans h2), iff_of_false (not_le.2 ?_) (not_le.2 ?_)⟩
    · exact hj.trans_le (nx_mono (Nat.zero_le n) (hw j))
    · exact ((lt_nx hK (nx_fix K (hw' i))).trans_le h2).trans_le (nx_mono (Nat.zero_le n) (hw' j))

end game

/-! ### Statements -/

/-- One more than the greatest variable. -/
def Term.bd : Term → ℕ
  | .var i => i + 1
  | .zero => 0
  | .add s t => max (Term.bd s) (Term.bd t)
  | .e t => Term.bd t

/-- One more than the greatest variable. -/
def Form.bd : Form → ℕ
  | .eq s t => max (Term.bd s) (Term.bd t)
  | .lt s t => max (Term.bd s) (Term.bd t)
  | .not φ => Form.bd φ
  | .and φ ψ => max (Form.bd φ) (Form.bd ψ)

theorem val_congr {N : Type u} [Base N] {v v' : ℕ → N} (t : Term)
    (h : ∀ i < Term.bd t, v i = v' i) : t.val v = t.val v' := by
  induction t with
  | var i => exact h i (Nat.lt_succ_self i)
  | zero => rfl
  | add s t is it =>
    simp only [Term.val]
    rw [is fun i hi => h i (lt_max_of_lt_left hi), it fun i hi => h i (lt_max_of_lt_right hi)]
  | e t it => simp only [Term.val]; rw [it h]

theorem form_congr {N : Type u} [Base N] {v v' : ℕ → N} (φ : Form)
    (h : ∀ i < Form.bd φ, v i = v' i) : φ.True v ↔ φ.True v' := by
  induction φ with
  | eq s t =>
    simp only [Form.True]
    rw [val_congr s fun i hi => h i (lt_max_of_lt_left hi),
      val_congr t fun i hi => h i (lt_max_of_lt_right hi)]
  | lt s t =>
    simp only [Form.True]
    rw [val_congr s fun i hi => h i (lt_max_of_lt_left hi),
      val_congr t fun i hi => h i (lt_max_of_lt_right hi)]
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ih ih' =>
    exact and_congr (ih fun i hi => h i (lt_max_of_lt_left hi))
      (ih' fun i hi => h i (lt_max_of_lt_right hi))

/-- Statements whose quantifiers run through fixed points. -/
inductive Gf
  | qf (φ : Form)
  | not (Φ : Gf)
  | and (Φ Ψ : Gf)
  | all (i : ℕ) (Φ : Gf)

namespace Gf

/-- Truth. `all i Φ`: "for every fixed point `x_i`, `Φ`". -/
def True {N : Type u} [Base N] : Gf → (ℕ → N) → Prop
  | qf φ, v => φ.True v
  | not Φ, v => ¬ Φ.True v
  | and Φ Ψ, v => Φ.True v ∧ Ψ.True v
  | all i Φ, v => ∀ g : N, Base.e g = g → Φ.True (Function.update v i g)

/-- One more than the greatest variable. -/
def bd : Gf → ℕ
  | qf φ => Form.bd φ
  | not Φ => Φ.bd
  | and Φ Ψ => max Φ.bd Ψ.bd
  | all _ Φ => Φ.bd

/-- The number of nested quantifiers. -/
def depth : Gf → ℕ
  | qf _ => 0
  | not Φ => Φ.depth
  | and Φ Ψ => max Φ.depth Ψ.depth
  | all _ Φ => Φ.depth + 1

theorem congr {N : Type u} [Base N] (Φ : Gf) : ∀ {v v' : ℕ → N}, (∀ i < Φ.bd, v i = v' i) →
    (Φ.True v ↔ Φ.True v') := by
  induction Φ with
  | qf φ => intro v v' h; exact form_congr φ h
  | not Φ ih => intro v v' h; exact not_congr (ih h)
  | and Φ Ψ ih ih' =>
    intro v v' h
    exact and_congr (ih fun i hi => h i (lt_max_of_lt_left hi))
      (ih' fun i hi => h i (lt_max_of_lt_right hi))
  | all i Φ ih =>
    intro v v' h
    refine forall_congr' fun g => imp_congr_right fun _ => ih fun j hj => ?_
    by_cases k : j = i
    · subst k; simp
    · rw [Function.update_of_ne k, Function.update_of_ne k]; exact h j hj

end Gf

section main
variable {N : Type u} [Omega N] {N' : Type u'} [Omega N']

theorem near_update {K M : ℕ} {w : ℕ → N} {w' : ℕ → N'} (h : Near K w w') {a : N} {a' : N'}
    (ha : Fix a) (ha' : Fix a') (h1 : ∀ j n, n ≤ K → (nx n a ≤ w j ↔ nx n a' ≤ w' j) ∧
      (nx n (w j) ≤ a ↔ nx n (w' j) ≤ a')) :
    Near K (Function.update w M a) (Function.update w' M a') := by
  intro i j n hn
  by_cases hi : i = M <;> by_cases hj : j = M
  · subst hi; subst hj
    simp only [Function.update_self]
    rcases Nat.eq_zero_or_pos n with rfl | k
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_false (not_le.2 (lt_nx k ha)) (not_le.2 (lt_nx k ha'))
  · subst hi
    simp only [Function.update_self, Function.update_of_ne hj]; exact (h1 j n hn).1
  · subst hj
    simp only [Function.update_self, Function.update_of_ne hi]; exact (h1 i n hn).2
  · simp only [Function.update_of_ne hi, Function.update_of_ne hj]; exact h i j n hn

theorem update_val {N : Type u} [Base N] {M : ℕ} (T : ℕ → Term) (hT : ∀ i, Term.bd (T i) ≤ M)
    (w : ℕ → N) (i : ℕ) (g : N) : Function.update (fun k => (T k).val w) i g =
      fun k => (Function.update T i (.var M) k).val (Function.update w M g) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Term.val]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    exact val_congr _ fun j hj => (Function.update_of_ne (by have := hT k; omega) _ _).symm

/-- Points that are the same terms in fixed points with nearly the same distances satisfy the same
statements. -/
theorem game (Φ : Gf) : ∀ (M : ℕ) (T : ℕ → Term), (∀ i, Term.bd (T i) ≤ M) →
    ∀ (w : ℕ → N) (w' : ℕ → N'), (∀ i, Fix (w i)) → (∀ i, Fix (w' i)) →
      (∀ j, M ≤ j → w j = Omega.first ∧ w' j = Omega.first) → Near (2 ^ Φ.depth) w w' →
        (Φ.True (fun i => (T i).val w) ↔ Φ.True fun i => (T i).val w') := by
  have rep : ∀ (M : ℕ) (w : ℕ → N) (w' : ℕ → N'),
      (∀ j, M ≤ j → w j = Omega.first ∧ w' j = Omega.first) →
        ∀ j, ∃ i ∈ Finset.range (M + 1), w j = w i ∧ w' j = w' i := by
    intro M w w' hb j
    rcases lt_or_ge j M with h | h
    · exact ⟨j, Finset.mem_range.2 (by omega), rfl, rfl⟩
    · exact ⟨M, Finset.mem_range.2 (by omega), by rw [(hb j h).1, (hb M le_rfl).1],
        by rw [(hb j h).2, (hb M le_rfl).2]⟩
  induction Φ with
  | qf φ =>
    intro M T hT w w' hw hw' hb h
    change φ.True _ ↔ φ.True _
    rw [← Form.true_subst, ← Form.true_subst]
    exact agree _ w hw w' hw' _ (rep M w w' hb) fun i j => h i j 0 (Nat.zero_le _)
  | not Φ ih => intro M T hT w w' hw hw' hb h; exact not_congr (ih M T hT w w' hw hw' hb h)
  | and Φ Ψ ih ih' =>
    intro M T hT w w' hw hw' hb h
    exact and_congr
      (ih M T hT w w' hw hw' hb (h.mono (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))))
      (ih' M T hT w w' hw hw' hb (h.mono (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))))
  | all i Φ ih =>
    intro M T hT w w' hw hw' hb h
    have hK : 1 ≤ 2 ^ Φ.depth := Nat.one_le_two_pow
    have h' : Near (2 * 2 ^ Φ.depth) w w' := h.mono (by simp [Gf.depth, pow_succ, mul_comm])
    have next : ∀ (g : N) (g' : N'), Fix g → Fix g' → (∀ j n, n ≤ 2 ^ Φ.depth →
        (nx n g ≤ w j ↔ nx n g' ≤ w' j) ∧ (nx n (w j) ≤ g ↔ nx n (w' j) ≤ g')) →
        (Φ.True (Function.update (fun k => (T k).val w) i g) ↔
          Φ.True (Function.update (fun k => (T k).val w') i g')) := by
      intro g g' hg hg' h1
      rw [update_val T hT, update_val T hT]
      refine ih (M + 1) _ (fun k => ?_) _ _ (fun k => ?_) (fun k => ?_) (fun k hk => ?_)
        (near_update (h'.mono (by omega)) hg hg' h1)
      · by_cases hk : k = i
        · subst hk; simp [Term.bd]
        · rw [Function.update_of_ne hk]; exact (hT k).trans (Nat.le_succ M)
      · by_cases hk : k = M
        · subst hk; simpa using hg
        · rw [Function.update_of_ne hk]; exact hw k
      · by_cases hk : k = M
        · subst hk; simpa using hg'
        · rw [Function.update_of_ne hk]; exact hw' k
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hb k (by omega)
    constructor
    · intro H g' hg'
      obtain ⟨g, hg, h1⟩ := move hK hw' hw (Finset.range (M + 1))
        (fun j => (rep M w w' hb j).imp fun _ k => ⟨k.1, k.2.2, k.2.1⟩) M (hb M le_rfl).2
        (hb M le_rfl).1 h'.symm hg'
      exact (next g g' hg hg' fun j n hn => ⟨(h1 j n hn).1.symm, (h1 j n hn).2.symm⟩).1 (H g hg)
    · intro H g hg
      obtain ⟨g', hg', h1⟩ := move hK hw hw' (Finset.range (M + 1)) (rep M w w' hb) M
        (hb M le_rfl).1 (hb M le_rfl).2 h' hg
      exact (next g g' hg hg' h1).2 (H g' hg')

/-- Only finitely many variables and fixed points matter. -/
theorem cut (Φ : Gf) (T : ℕ → Term) :
    Φ.True (fun i => (T i).val fun j => nx j (Omega.first : N)) ↔
      Φ.True (fun i => (if i < Φ.bd then T i else .zero).val fun j =>
        nx (if j < (Finset.range Φ.bd).sup fun i => Term.bd (T i) then j else 0)
          (Omega.first : N)) := by
  refine Φ.congr fun i hi => ?_
  simp only [hi, if_true]
  refine val_congr _ fun j hj => ?_
  have : j < (Finset.range Φ.bd).sup fun i => Term.bd (T i) :=
    hj.trans_le (Finset.le_sup (f := fun i => Term.bd (T i)) (Finset.mem_range.2 hi))
  simp only [this, if_true]

/-- **Terms in the first fixed points satisfy the same statements everywhere.** -/
theorem same (Φ : Gf) (T : ℕ → Term) :
    Φ.True (fun i => (T i).val fun j => nx j (Omega.first : N)) ↔
      Φ.True (fun i => (T i).val fun j => nx j (Omega.first : N')) := by
  let B := Φ.bd
  let T1 : ℕ → Term := fun i => if i < B then T i else .zero
  let M := (Finset.range B).sup fun i => Term.bd (T i)
  have hT : ∀ i, Term.bd (T1 i) ≤ M := fun i => by
    by_cases hi : i < B
    · simp only [T1, hi, if_true]
      exact Finset.le_sup (f := fun i => Term.bd (T i)) (Finset.mem_range.2 hi)
    · simp only [T1, hi, if_false]; exact Nat.zero_le _
  let k : ℕ → ℕ := fun j => if j < M then j else 0
  have hf : Fix (Omega.first : N) := Omega.first_fix.1
  have hf' : Fix (Omega.first : N') := Omega.first_fix.1
  refine (cut Φ T).trans (Iff.trans ?_ (cut Φ T).symm)
  refine game Φ M T1 hT _ _ (fun i => nx_fix _ hf) (fun i => nx_fix _ hf') (fun j hj => ?_)
    fun i j n _ => ?_
  · have : k j = 0 := if_neg (not_lt.2 hj)
    change nx (k j) _ = _ ∧ nx (k j) _ = _
    rw [this]; exact ⟨rfl, rfl⟩
  · rw [← nx_add, ← nx_add, nx_index hf, nx_index hf']

end main

/-! ### The ordinals below `ε_ ω` -/

theorem fixed_below {g : Set.Iio (ε_ (ω : Ordinal.{0}))} (h : Base.e g = g) :
    ∃ i : ℕ, g.1 = ε_ (i : Ordinal.{0}) := by
  obtain ⟨i, hi⟩ := fixed_epsilon (congrArg Subtype.val h)
  have h3 : i < ω := (veblen_lt_veblen_iff_right (o := 1)).1 (hi.trans_lt g.2)
  obtain ⟨i, rfl⟩ := lt_omega0.1 h3
  exact ⟨i, hi.symm⟩

/-- The `i`-th fixed point below `ε_ ω`. -/
noncomputable def ep (i : ℕ) : Set.Iio (ε_ (ω : Ordinal.{0})) :=
  ⟨ε_ (i : Ordinal.{0}), (veblen_lt_veblen_iff_right (o := 1)).2 (natCast_lt_omega0 i)⟩

theorem ep_fix (i : ℕ) : Base.e (ep i) = ep i := Subtype.ext (omega0_opow_epsilon _)

theorem ep_lt {i j : ℕ} : ep i < ep j ↔ i < j := by
  change ε_ (i : Ordinal.{0}) < ε_ (j : Ordinal.{0}) ↔ _
  rw [veblen_lt_veblen_iff_right (o := 1)]; exact Nat.cast_lt

theorem eq_ep {g : Set.Iio (ε_ (ω : Ordinal.{0}))} (h : Base.e g = g) : ∃ i : ℕ, g = ep i := by
  obtain ⟨i, hi⟩ := fixed_below h; exact ⟨i, Subtype.ext hi⟩

theorem ep_inj {i j : ℕ} (h : ep i = ep j) : i = j := by
  rcases lt_trichotomy i j with k | k | k
  · exact absurd h (ep_lt.2 k).ne
  · exact k
  · exact absurd h (ep_lt.2 k).ne'

open Classical in
/-- The next fixed point. -/
noncomputable def nextEp (g : Set.Iio (ε_ (ω : Ordinal.{0}))) : Set.Iio (ε_ (ω : Ordinal.{0})) :=
  if h : ∃ i, g = ep i then ep (Classical.choose h + 1) else g

theorem nextEp_ep (i : ℕ) : nextEp (ep i) = ep (i + 1) := by
  have h : ∃ j, ep i = ep j := ⟨i, rfl⟩
  rw [nextEp, dif_pos h, ← ep_inj (Classical.choose_spec h)]

/-- **The list with the four axioms is true below `ε_ ω`.** -/
noncomputable instance soundOmega : Omega (Set.Iio (ε_ (ω : Ordinal.{0}))) where
  first := ep 0
  next := nextEp
  first_fix := ⟨ep_fix 0, fun g hg => by
    obtain ⟨i, rfl⟩ := eq_ep hg
    exact not_lt.1 fun h => Nat.not_lt_zero i (ep_lt.1 h)⟩
  next_fix g hg := by
    obtain ⟨i, rfl⟩ := eq_ep hg
    rw [nextEp_ep]; exact ⟨ep_fix _, ep_lt.2 (Nat.lt_succ_self i)⟩
  next_le g h hg hh k := by
    obtain ⟨i, rfl⟩ := eq_ep hg
    obtain ⟨j, rfl⟩ := eq_ep hh
    rw [nextEp_ep]
    exact not_lt.1 fun h => by have h1 := ep_lt.1 k; have h2 := ep_lt.1 h; omega
  prev g hg k := by
    obtain ⟨i, rfl⟩ := eq_ep hg
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := ep_lt.1 k; omega⟩
    exact ⟨ep j, ep_fix j, nextEp_ep j⟩

theorem nx_ep (j : ℕ) : nx j (Omega.first : Set.Iio (ε_ (ω : Ordinal.{0}))) = ep j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [nx_succ, ih]; exact nextEp_ep j

/-- Every ordinal below `ε_ ω` is the value of a term in the fixed points. -/
theorem exists_term (x : Ordinal.{0}) (hx : x < ε_ ω) :
    ∃ t : Term, t.ord (fun j => ε_ (j : Ordinal.{0})) = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨.zero, rfl⟩
    by_cases hf : ω ^ x = x
    · obtain ⟨i, hi⟩ := fixed_below (g := ⟨x, hx⟩) (Subtype.ext hf)
      exact ⟨.var i, hi.symm⟩
    have h1 : ω ^ log ω x ≤ x := opow_log_le_self ω h0
    have h2 : log ω x < x := by
      refine lt_of_le_of_ne (log_le_self ω x) fun h => hf ?_
      rw [h] at h1
      exact le_antisymm h1 (right_le_opow x one_lt_omega0)
    obtain ⟨s, hs⟩ := ih _ h2 (h2.trans hx)
    obtain ⟨t, ht⟩ := ih _ (sub_first_lt h0) ((sub_first_lt h0).trans hx)
    exact ⟨.add (.e s) t, by simp only [Term.ord, hs, ht, Ordinal.add_sub_cancel_of_le h1]⟩

/-- **Complete for quantifiers over fixed points.** If "there are points `x` with `Φ`" is true below
`ε_ ω`, where the quantifiers of `Φ` run through fixed points, then it holds in every structure with
the list `Omega`; the examples are plain terms in the first fixed points. -/
theorem complete_gen (Φ : Gf) (h : ∃ v : ℕ → Set.Iio (ε_ (ω : Ordinal.{0})), Φ.True v) :
    ∃ T : ℕ → Term, ∀ (N : Type u) [Omega N],
      Φ.True (fun i => (T i).val fun j => nx j (Omega.first : N)) := by
  obtain ⟨v, hv⟩ := h
  choose T hT using fun i => exists_term (v i).1 (v i).2
  refine ⟨T, fun N _ => (same (N := Set.Iio (ε_ (ω : Ordinal.{0}))) Φ T).1 ?_⟩
  have : (fun i => (T i).val fun j => nx j (Omega.first : Set.Iio (ε_ (ω : Ordinal.{0})))) = v := by
    funext i
    refine Subtype.ext ?_
    rw [Term.ord_eq, ← hT i]
    congr 1; funext j; rw [nx_ep]; rfl
  rw [this]; exact hv

/-- **Sound and complete.** -/
theorem complete_gen_iff (Φ : Gf) : (∃ v : ℕ → Set.Iio (ε_ (ω : Ordinal.{0})), Φ.True v) ↔
    ∀ (N : Type 1) [Omega N], ∃ v : ℕ → N, Φ.True v :=
  ⟨fun h N _ => (complete_gen Φ h).elim fun _ hT => ⟨_, hT N⟩, fun h => h _⟩

end LogicUnity.CrossRepo.RoadFoothillsGenerators

#print axioms LogicUnity.CrossRepo.RoadFoothillsGenerators.complete_gen_iff
