import LogicUnity.CrossRepo.ConeDownGlobalRank
import LogicUnity.CrossRepo.ConeDownJointHull

/-!
# Local selection through an arbitrary stack of owners

A world supplies one reply per owner. A conditional comparison at slot `j`
fixes only its reply. A test permits local selection there when it can use
a different branch for each member of the input family, subject to exactly
the demands visible in that input's hull.

The family rank at level `k` is the least test compatible with all earlier
slots, the zero tree, and successor. No equations relating independently
chosen answers to a repeated request are used.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownGlobal
  (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds
   canonical_bounds canonical_equations inner_bounds inner_equations path_i
   path_b read_path extensive_read path_read incr_seed extensive_mu
   pending_zero_path incr_pending_zero inner_zero_path)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

abbrev T (k : ℕ) := Tree (sig k)
abbrev World := ∀ k : ℕ, T k

def answers (w : World) : ∀ k, Answers (sig k)
  | 0 => fun i => False.elim (by have := i.isLt; simp [sig] at this)
  | k + 1 => push (answers w k) (w k)

theorem answers_update (w : World) (k : ℕ) (x : T k) (n : ℕ) (hn : n ≤ k) :
    answers (Function.update w k x) n = answers w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [answers, answers, ih (by omega), Function.update_of_ne (by omega : n ≠ k)]

theorem answers_extend (w : World) (k : ℕ) (x : T k) :
    answers (Function.update w k x) (k + 1) = push (answers w k) x := by
  rw [answers, answers_update w k x k le_rfl, Function.update_self]

abbrev Score (α : Type) := O → Fam α → Prop
abbrev Observe (α : Type) := World → α → α → Prop

def treeObs (k : ℕ) : Observe (T k) := fun w => Path (answers w k)

def Above {α : Type} (R : Observe α) (X Y : Fam α) :=
  ∀ ⦃y⦄, Y y → ∃ x, X x ∧ ∀ w, R w x y

/-- Ordinary closure of a score, before adding any owner tests. -/
structure Closed {α : Type} (R : Observe α) (S : Score α) : Prop where
  refl : ∀ w x, R w x x
  project : ∀ {t X Y}, S t X → Above R X Y → S t Y
  weaken : ∀ {t u X}, S t X → u ≤ t → S u X
  join : ∀ {t X}, (∃ v, S v X) → (∀ u < t, ∃ v, u < v ∧ S v X) → S t X

structure Input (j : ℕ) (a : O) : Prop where
  e : E a
  low : baseN j ≤ a
  high : a < ΩN (j + 1)

abbrev Hull (N j : ℕ) (a z : O) := GenHull [baseN N] (fsN N j) a z

/-- Demands at a test include its zero case and the successors of visible indices. -/
inductive Request (N j : ℕ) (a t : O) : O → Prop
  | zero : Request N j a t 0
  | succ {z} : z < t → Hull N j a z → Request N j a t (z + 1)

theorem Request.le {N j : ℕ} {a t m : O} (h : Request N j a t m) : m ≤ t := by
  cases h with
  | zero => exact zero_le
  | succ l _ => exact Order.add_one_le_of_lt l

theorem Request.le_input {N j : ℕ} (hj : j < N) {a m : O} (ha : Input j a)
    (h : Request N j a (ΩN (j + 1)) m) : m ≤ a := by
  cases h with
  | zero => exact zero_le
  | succ l c => exact Order.add_one_le_of_lt (oldHull_gen hj ha.e l c)

/-- Conditional branch selection. One member of the approximating family must
work in every world whose specified slot has the given current value. -/
def Select {α : Type} (R : Observe α) {j : ℕ} (X : Fam (T j)) (L P : Fam α) :=
  ∀ ⦃x⦄, X x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ ∀ w, w j = x → R w u v

def Diagonal {α : Type} (N j : ℕ) (I : Score (T j)) (R : Observe α) (S : Score α) :=
  ∀ ⦃t P⦄, (∀ ⦃a X m⦄, Input j a → I a X → Request N j a t m →
    ∃ L, S m L ∧ Select R X L P) → S t P

def Next {α : Type} (s : α → α) (P : Fam α) : Fam α := fun w => ∃ u, P u ∧ w = s u

def All {α : Type} (B : α → Prop) (P : Fam α) := ∀ x, P x → B x

def Any {α : Type} (_ : α) := True

theorem all_any {α : Type} (X : Fam α) : All Any X := fun _ _ => trivial

structure Admissible (N k : ℕ) (I : ∀ j, j < k → Score (T j)) (S : Score (T k)) : Prop
    extends Closed (treeObs k) S where
  zero : ∀ P, S 0 P
  succ : ∀ {t P}, S t P → S (t + 1) (Next Tree.s P)
  diag : ∀ j (hj : j < k), Diagonal N j (I j hj) (treeObs k) S

/-- Quantify over the admissible tests at this level, using the already defined
family ranks at the earlier slots. -/
def Rated (N k : ℕ) : Score (T k) :=
  fun t X => ∀ S, Admissible N k (fun j _ => Rated N j) S → S t X
termination_by k

variable {N k j : ℕ}

abbrev Valid (N k : ℕ) := Admissible N k (fun j _ => Rated N j)

theorem rated_iff {t : O} {X : Fam (T k)} :
    Rated N k t X ↔ ∀ S, Valid N k S → S t X := by
  rw [Rated]

theorem rated_valid (N k : ℕ) : Valid N k (Rated N k) where
  refl := fun _ _ => .refl _
  project := by
    intro t X Y h e
    exact rated_iff.mpr fun S hs => hs.project (rated_iff.mp h S hs) e
  weaken := by
    intro t u X h l
    exact rated_iff.mpr fun S hs => hs.weaken (rated_iff.mp h S hs) l
  join := by
    rintro t X ⟨v, h⟩ co
    apply rated_iff.mpr
    intro S hs
    refine hs.join ⟨_, rated_iff.mp h S hs⟩ ?_
    intro u l
    obtain ⟨r, ur, hr⟩ := co u l
    exact ⟨r, ur, rated_iff.mp hr S hs⟩
  zero := fun _ => rated_iff.mpr fun _ h => h.zero _
  succ := fun h => rated_iff.mpr fun S hs => hs.succ (rated_iff.mp h S hs)
  diag := by
    intro j hj t P co
    apply rated_iff.mpr
    intro S hs
    apply hs.diag j hj
    intro a X m ha hx req
    obtain ⟨L, l, p⟩ := co ha hx req
    exact ⟨L, rated_iff.mp l S hs, p⟩

theorem rated_join {t : O} {X : Fam (T k)}
    (co : ∀ u < t, ∃ v, u < v ∧ Rated N k v X) : Rated N k t X :=
  (rated_valid N k).join ⟨0, (rated_valid N k).zero _⟩ co

section Actions

variable {α β : Type} {R : Observe α} {Q : Observe β} {S : Score α}
  {B : α → Prop} {op : α → β → α}

def Action {α β : Type} (S : Score α) (B : α → Prop) (op : α → β → α) : Score β :=
  fun t L => ∀ ⦃v G⦄, All B G → S v G → S (bill v t) (pair op G L)

def Preserves {α β : Type} (R : Observe α) (Q : Observe β)
    (B : α → Prop) (op : α → β → α) :=
  ∀ ⦃w u v⦄, Q w u v → ∀ g, B g → R w (op g u) (op g v)

theorem action_closed (c : Closed R S) (re : ∀ w x, Q w x x) (mo : Preserves R Q B op) :
    Closed Q (Action S B op) where
  refl := re
  project := by
    intro t X Y d sub v G hG h
    apply c.project (d hG h)
    rintro _ ⟨g, hg, b, hb, rfl⟩
    obtain ⟨a, ha, l⟩ := sub hb
    exact ⟨_, ⟨g, hg, a, ha, rfl⟩, fun w => mo (l w) g (hG g hg)⟩
  weaken := fun d l _ _ hG h =>
    c.weaken (d hG h) (add_le_add le_rfl (opow_le_opow_right omega0_pos l))
  join := by
    rintro t X ⟨s, d⟩ co v G hG h
    refine c.join ⟨_, d hG h⟩ ?_
    intro z hz
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨_, hz.trans_le (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := s)))), d hG h⟩
    obtain ⟨y, yt, l⟩ := O11Gain2.pre
      ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) ht hz
    obtain ⟨r, yr, hr⟩ := co y yt
    exact ⟨_, l r yr, hr hG h⟩

theorem action_diagonal {I : Score (T j)} (hj : j < N) (c : Closed R S)
    (d : Diagonal N j I R S) (mo : Preserves R Q B op) :
    Diagonal N j I Q (Action S B op) := by
  intro t P choose v G hG h
  apply d
  intro a X m ha hx req
  have aux {u : O} (hreq : Request N j a t u) (le : m ≤ bill v u) :
      ∃ L, S m L ∧ Select R X L (pair op G P) := by
    obtain ⟨L, l, sub⟩ := choose ha hx hreq
    refine ⟨_, c.weaken (l hG h) le, ?_⟩
    rintro x he _ ⟨g, hg, b, hb, rfl⟩
    obtain ⟨y, hy, rel⟩ := sub he hb
    exact ⟨_, ⟨g, hg, y, hy, rfl⟩, fun w hw => mo (rel w hw) g (hG g hg)⟩
  rcases eq_zero_or_pos t with rfl | ht
  · exact aux .zero req.le
  cases req with
  | zero => exact aux .zero zero_le
  | succ hz hc =>
    obtain ⟨y, l, hy, m⟩ := interpolate_gen hj ha.e hc ht v hz
    exact aux (.succ l hy) (Order.add_one_le_of_lt m)

theorem action_succ (c : Closed R S)
    {s : β → β} {t : O} {L : Fam β}
    (closed : ∀ g, B g → ∀ b, L b → B (op g b))
    (sel : ∀ w g b n, R w (dy (fun e => op e b) g (n + 1)) (op g (s b)))
    (d : Action S B op t L) : Action S B op (t + 1) (Next s L) := by
  intro v G hG h
  have aux (j : ℕ) : ∃ H, All B H ∧ S (v + ω ^ t * (j : O)) H ∧
      ∀ g, G g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨G, hG, h, fun _ e _ _ => e⟩
    | succ j ih =>
      obtain ⟨H, hH, e, l⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, ?_, d hH e, ?_⟩
      · rintro _ ⟨g, hg, b, hb, rfl⟩
        exact closed g (hH g hg) b hb
      · intro g hg b hb
        rw [Function.iterate_succ_apply']
        exact ⟨_, l g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : S (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) (pair op G (Next s L)) := by
    obtain ⟨H, _, e, m⟩ := aux (2 ^ (n + 1))
    apply c.project e
    rintro _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, m g hg b hb, fun w => sel w g b n⟩
  rw [bill, opow_add_one]
  refine c.join ⟨_, sub 0⟩ ?_
  intro z hz
  have norm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof norm hz
  exact ⟨_, hj.trans (norm.strictMono
    (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j))), sub j⟩

theorem rated_action (hk : k ≤ N) (c : Closed R S)
    (d : ∀ j, j < k → Diagonal N j (Rated N j) R S)
    (B : α → Prop) (op : α → T k → α)
    (mo : Preserves R (treeObs k) B op)
    (zero : ∀ Y, Action S B op 0 Y)
    (closed : ∀ g, B g → ∀ b, B (op g b))
    (sel : ∀ w g b n, R w (dy (fun e => op e b) g (n + 1)) (op g (.s b)))
    {i : O} {X : Fam (T k)} (h : Rated N k i X) : Action S B op i X := by
  apply rated_iff.mp h
  exact ⟨action_closed c (fun _ _ => .refl _) mo, zero,
    fun e => action_succ c (fun g hg b _ => closed g hg b) sel e,
    fun j hj => action_diagonal (hj.trans_le hk) c (d j hj) mo⟩

end Actions

#print axioms rated_valid
#print axioms action_diagonal
#print axioms rated_action

end LogicUnity.CrossRepo.ConeDownGlobalUniform
