import LogicUnity.CrossRepo.RealizeQiComparison
import LogicUnity.CrossRepo.RealizeFiniteOrbits

/-!
# The full inverse limit of the finite application tables

A point specifies one positive residue at each level. The two Laver
operations live on the whole compact space. Neither their definition
nor their laws require nontrivial moving maps or totality of F.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver
open RealizeQiComparison (prev prev_first)

def Coherent (f : ℕ → ℕ) := ∀ n, ∃ a, ∀ i ≤ n, evalL i a = f i

abbrev Point := {f : ℕ → ℕ // Coherent f}

def word (a : LTerm) : Point := ⟨fun i => evalL i a, fun _ => ⟨a,fun _ _ => rfl⟩⟩

def gen := word .gen

def top : Point := ⟨fun i => 2^i, fun n => ⟨dyadic n, fun i b =>
  (eval_dvd _ b).mp (by rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) le_rfl]; exact pow_dvd_pow 2 b)⟩⟩

variable (x y z : Point)

theorem ext (e : ∀ n, x.val n = y.val n) : x = y := Subtype.ext (funext e)

theorem range (n : ℕ) : 0 < x.val n ∧ x.val n ≤ 2^n := by
  obtain ⟨a,h⟩ := x.prop n
  rw [←h n le_rfl]
  exact evalL_range _ _

theorem project {i n : ℕ} (h : i ≤ n) : PositiveResidue (2^i) (x.val n) = x.val i := by
  obtain ⟨a,b⟩ := x.prop n
  rw [← b _ h,← b _ le_rfl,evalL_residue h]

theorem coherent_iff (f : ℕ → ℕ) : Coherent f ↔
    (∀ n, 0 < f n ∧ f n ≤ 2^n) ∧
    ∀ n i, i ≤ n → PositiveResidue (2^i) (f n) = f i := by
  refine ⟨fun h => ⟨range ⟨f,h⟩,fun _ _ l => project ⟨f,h⟩ l⟩,?_⟩
  rintro ⟨b,p⟩ n
  refine ⟨shiftWord (f n-1),fun i l => ?_⟩
  rw [shiftWord_eval,Nat.sub_add_cancel (b n).1,p _ _ l]

def sample (n : ℕ) : LTerm := shiftWord (x.val n - 1)

theorem sample_eq {i n : ℕ} (h : i ≤ n) : evalL i (sample x n) = x.val i := by
  rw [sample,shiftWord_eval,Nat.sub_add_cancel (range x n).1,project x h]

theorem earlier {i n : ℕ} (h : i ≤ n) (e : x.val n = y.val n) : x.val i = y.val i := by
  rw [← project x h,← project y h,e]

def app : Point := ⟨fun i => value (2^i) (x.val i) (y.val i), by
  intro n
  refine ⟨.dot (sample x n) (sample y n), fun i h => ?_⟩
  change value (2^i) (evalL i _) (evalL i _) = _
  rw [sample_eq x h,sample_eq y h]⟩

@[simp] theorem app_at (n : ℕ) :
    (app x y).val n = value (2^n) (x.val n) (y.val n) := rfl

@[simp] theorem app_word (a b : LTerm) : app (word a) (word b) = word (.dot a b) := rfl

theorem ld : app x (app y z) = app (app x y) (app x z) := by
  apply ext
  intro n
  have d := dyadicLD n (sample x n) (sample y n) (sample z n)
  simp only [evalL,sample_eq _ le_rfl] at d
  exact d

@[simp] theorem app_top : app x top = top :=
  ext _ _ (fun n => dyadic_top n _ (range x n).1 (range x n).2)

@[simp] theorem top_app : app top x = x :=
  ext _ _ (fun n => (value_source _).top (range x n).1 (range x n).2)

theorem gen_inj : app x gen = app y gen ↔ x = y := by
  refine ⟨fun e => ext _ _ fun n => ?_,congrArg (fun t => app t gen)⟩
  have h : value (2^n) (x.val n) 1 = value (2^n) (y.val n) 1 :=
    congrArg (fun t : Point => t.val n) e
  rw [← prev_first (range x n),h,prev_first (range y n)]

theorem first_prev {n r : ℕ} (b : 0 < r ∧ r ≤ 2^n) :
    (0 < prev n r ∧ prev n r ≤ 2^n) ∧ value (2^n) (prev n r) 1 = r := by
  unfold prev
  split
  · rename_i e
    rw [e,(value_source _).top Nat.one_pos Nat.one_le_two_pow]
    exact ⟨⟨Nat.two_pow_pos _,le_rfl⟩,rfl⟩
  · rw [(value_source _).first (by omega) (by omega)]
    omega

def back : Point := ⟨fun i => prev i (x.val i), by
  intro n
  let a := shiftWord (prev n (x.val n)-1)
  obtain ⟨b,e⟩ := first_prev (range x n)
  have h : evalL n a = prev n (x.val n) := by
    rw [show a = shiftWord _ from rfl,shiftWord_eval,Nat.sub_add_cancel b.1,
        positiveResidue_identity b.1 b.2]
  have q : (word (.dot a .gen)).val n = x.val n := by
    change value (2^n) (evalL n a) 1 = _
    rw [h,e]
  refine ⟨a,fun i l => ?_⟩
  have p : value (2^i) (evalL i a) 1 = x.val i := earlier _ _ l q
  change evalL i a = prev i (x.val i)
  rw [← p,prev_first (evalL_range i a)]⟩

@[simp] theorem back_gen : app (back x) gen = x :=
  ext _ _ fun n => (first_prev (range x n)).2

@[simp] theorem gen_back : back (app x gen) = x := (gen_inj _ _).mp (back_gen _)

def comp := back (app x (app y gen))

theorem comp_at (n : ℕ) : (comp x y).val n =
    prev n (value (2^n) (x.val n) (value (2^n) (y.val n) 1)) := rfl

@[simp] theorem comp_gen : app (comp x y) gen = app x (app y gen) := back_gen _

theorem comp_word (w : LTerm) : app (comp x y) (word w) = app x (app y (word w)) := by
  induction w with
  | gen => exact comp_gen _ _
  | dot a b ha hb =>
    rw [← app_word,ld,ha,hb,ld y,ld x (app y (word a)) (app y (word b))]

theorem comp_app : app (comp x y) z = app x (app y z) := by
  apply ext
  intro n
  have h := congrArg (fun t : Point => t.val n) (comp_word x y (sample z n))
  have e : (word (sample z n)).val n = z.val n := sample_eq z le_rfl
  simpa only [app_at,e] using h

theorem assoc : comp (comp x y) z = comp x (comp y z) := by
  rw [← gen_inj,comp_gen,comp_app,comp_gen,comp_gen]

@[simp] theorem top_comp : comp top x = x := by rw [← gen_inj,comp_gen,top_app]

@[simp] theorem comp_top : comp x top = x := by rw [← gen_inj,comp_gen,top_app]

theorem square : comp (app x y) x = comp x y := by rw [← gen_inj,comp_gen,comp_gen,ld x y gen]

theorem comp_eq_of_top {n : ℕ} (e : x.val n = 2^n) : (comp x y).val n = y.val n := by
  have h : x.val n = top.val n := e
  conv_rhs => rw [← top_comp y]
  rw [comp_at,comp_at,h]

theorem app_comp_level (x y z : Point) (n : ℕ) :
    (app x (comp y z)).val n = (comp (app x y) (app x z)).val n := by
  by_cases e : y.val n = 2^n
  · have t : (app x y).val n = 2^n := by
      rw [app_at,e]
      exact dyadic_top n _ (range x n).1 (range x n).2
    rw [comp_eq_of_top _ _ t,app_at,comp_eq_of_top y z e,app_at]
  · rw [←square y z,app_comp_level x (app y z) y n,ld x y z,square]
termination_by 2^n - y.val n
decreasing_by
  obtain ⟨p,b⟩ := range y n
  obtain ⟨q,d⟩ := range z n
  have lt := (value_range p b q d).2.2 (lt_of_le_of_ne b e)
  rw [app_at]
  omega

theorem app_comp : app x (comp y z) = comp (app x y) (app x z) :=
  ext _ _ (app_comp_level x y z)

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.comp_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.assoc
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.square
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.app_comp
