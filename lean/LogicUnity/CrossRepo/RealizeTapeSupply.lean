import LogicUnity.CrossRepo.RealizeTapeJoin

/-!
# Removing the width parameter from the chart-supply problem

Repeatedly joining the two-row base passes m ↦ m·2^m to the next
piece. Consequently admitting every valid tape at some finite level
already supplies every positive input, with the same level for all
inputs up to the stated bound.
-/

namespace LogicUnity.CrossRepo.RealizeTapeSupply

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteSourceSupply AppFiniteLimitTransport
open AppSingleLevelPathBudget AppSingleLevelQiEvaluator RealizeAdmittedChart
open RealizeTapeJoin RealizeTapeRecognition RealizeTapeMinimum OmegaLinedSeeds
open QiEvaluator

variable {K m c x y z u : ℕ} {P Q : Pat}

theorem as_through (C : Chart K m P) :
    Through K P (C.theta 0) (C.theta 1) (C.theta 2) C.top :=
  ⟨C.theta,of_chart C,rfl,rfl,rfl,rfl⟩

theorem as_chart (r : Through K P c x y z) (l : Lined K c m x y) :
    ∃ C : Chart K m P, C.theta 0 = c ∧ C.theta 1 = x ∧ C.theta 2 = y ∧ C.top = z := by
  obtain ⟨θ,D,rfl,rfl,rfl,rfl⟩ := r
  obtain ⟨C,rfl⟩ := D.chart l
  exact ⟨C,rfl,rfl,rfl,rfl⟩

theorem as_one (r : Through K P c x y z) : Lined K c 1 x y := by
  obtain ⟨θ,D,rfl,rfl,rfl,_⟩ := r
  exact D.lining

theorem run (r : Through K P c x y z) (hm : 0 < m) (l : Lined K c m x y) :
    ∃ u, Computes P m u ∧ Lined K c u x z ∧ c + 2^u ≤ z := by
  obtain ⟨C,a,b,_,d⟩ := as_chart r l
  obtain ⟨u,e,w⟩ := eval_chart _ C hm C.key_lt_table
  have h : C.top < K := C.good.active
  rw [d] at h
  rw [a,b,d] at w
  exact ⟨u,eval_sound e,w,lined_pow w h⟩

theorem pass (r : Through K P c x y z) (v : Computes P m u) (l : Lined K c m x y) :
    Lined K c u x z := by
  obtain ⟨w,b,g,_⟩ := run r v.positive.1 l
  rwa [v.functional b]

theorem base_valid : Valid base := valid_iff_syntax.mpr (by decide)

def prelude : ℕ → Pat
  | 0 => base
  | n+1 => joinTape (prelude n) base

def capacity : ℕ → ℕ
  | 0 => 2
  | n+1 => capacity n * 2 ^ capacity n

theorem prelude_valid (n : ℕ) : Valid (prelude n) := by
  induction n with
  | zero => exact base_valid
  | succ n ih => exact join_valid ih base_valid

theorem prelude_length (n : ℕ) : (prelude n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prelude,join_length,ih];rfl

theorem capacity_ge (n : ℕ) : n+2 ≤ capacity n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : Computes base (capacity n) (capacity (n+1)) :=
      .zero (by decide) (by omega)
    have := h.input_lt_output
    omega

theorem prelude_lining (n : ℕ) (r : Through K (prelude n) c x y z) :
    Lined K c (capacity n) x z := by
  induction n generalizing z with
  | zero =>
    have h : Computes base 1 (capacity 0) := .zero (by decide) (by decide)
    exact pass r h (as_one r)
  | succ n ih =>
    obtain ⟨u,A,B⟩ := (compose (prelude_valid n) base_valid).mp r
    have h : Computes base (capacity n) (capacity (n+1)) :=
      .zero (by decide) (by have := capacity_ge n; omega)
    exact pass B h (ih A)

def prepare (n : ℕ) (P : Pat) := joinTape (prelude n) P

theorem prepare_valid (p : Valid P) (n : ℕ) : Valid (prepare n P) :=
  join_valid (prelude_valid _) p

theorem prepare_length (p : Valid P) (n : ℕ) :
    (prepare n P).length = P.length + n + 1 := by
  rw [prepare,join_length,prelude_length]
  have := p.base_len
  omega

theorem supply {n : ℕ} (p : Valid P) (C : Chart K 1 (prepare n P))
    (h : 0 < m) (l : m ≤ capacity n) :
    ∃ D : Chart K m P, D.theta 0 = C.theta 0 ∧ D.theta 1 = C.theta 1 ∧ D.top = C.top := by
  obtain ⟨t,A,B⟩ := (compose (prelude_valid n) p).mp (as_through C)
  have tk : t < K := by
    obtain ⟨_,H,_,_,_,rfl⟩ := A
    exact H.good.active
  obtain ⟨D,a,b,_,d⟩ := as_chart B (shorten h l (prelude_lining n A) tk)
  exact ⟨D,a,b,d⟩

theorem prepared_budget {n : ℕ} {xs : List ℕ} (p : Valid P)
    (a : Admitted (prepare n P) xs) (h : 0 < m) (l : m ≤ capacity n) :
    ∃ u, eval (2^(last xs+1)) P m = some u ∧ Computes P m u ∧
      read xs 0 + 2^u ≤ last xs ∧ Acc (Move m) P := by
  obtain ⟨C,b,k⟩ := to_chart a (Nat.lt_succ_self _)
  obtain ⟨D,d,_,f⟩ := supply p C h l
  obtain ⟨u,e,w⟩ := eval_chart _ D h D.key_lt_table
  have g := lined_pow w D.good.active
  change D.theta 0 + 2^u ≤ D.top at g
  rw [d,f,k,b] at g
  exact ⟨u,e,eval_sound e,g,D.acces⟩

def Admission : Prop := ∀ P, Valid P → ∃ xs, Admitted P xs

def Supply : Prop := ∀ P, Valid P → ∀ m, 0 < m → ∃ K, Nonempty (Chart K m P)

theorem admission_iff : Admission ↔ Supply := by
  constructor
  · intro f P p m h
    obtain ⟨xs,a⟩ := f _ (prepare_valid p m)
    obtain ⟨C,_⟩ := to_chart a (Nat.lt_succ_self _)
    obtain ⟨D,_⟩ := supply p C h ((Nat.le_add_right m 2).trans (capacity_ge m))
    exact ⟨_,⟨D⟩⟩
  · intro f P p
    obtain ⟨_,⟨C⟩⟩ := f P p 1 (by decide)
    exact ⟨_,RealizeAdmittedChart.admitted C⟩

theorem of_F (h : LaverDoughertyJech.FTotal) : Admission := by
  intro P p
  obtain ⟨xs,a⟩ := RealizeOrbitTapes.all_valid.mp h P p
  exact ⟨xs,a.1⟩

theorem total (a : Admission) : AppReverseF.QiTotal := by
  intro P p m h
  obtain ⟨_,⟨C⟩⟩ := admission_iff.mp a P p m h
  obtain ⟨u,r,_⟩ := eval_chart _ C h C.key_lt_table
  exact ⟨u,eval_sound r⟩

theorem bounded (a : Admission) (p : Valid P) (h : 0 < m) : Acc (Move m) P := by
  obtain ⟨_,⟨C⟩⟩ := admission_iff.mp a P p m h
  exact C.acces

end LogicUnity.CrossRepo.RealizeTapeSupply

#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.prelude_lining
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.supply
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.prepared_budget
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.admission_iff
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.of_F
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.total
#print axioms LogicUnity.CrossRepo.RealizeTapeSupply.bounded
