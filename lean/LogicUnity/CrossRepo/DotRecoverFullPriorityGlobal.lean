import LogicUnity.CrossRepo.DotRecoverFullPriority
import LogicUnity.CrossRepo.DotRecoverFullInterpolation
import Mathlib.Tactic.FieldSimp

namespace LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal
open LogicUnity.CrossRepo.DotRecoverFullPriority
open LogicUnity.CrossRepo.DotRecoverFullInterpolation
variable {n : ℕ}

def squeeze (x : ℚ) : ℚ := x/(1+|x|)

theorem squeeze_bounds (x : ℚ) : -1<squeeze x ∧ squeeze x<1 := by
  have H : 0<1+|x| := by positivity
  unfold squeeze
  rw [lt_div_iff₀ H,div_lt_iff₀ H]
  have A := le_abs_self x
  have B := neg_le_abs x
  constructor <;> linarith

theorem squeeze_strict : StrictMono squeeze := by
  intro x y H
  have A : 0<1+|x| := by positivity
  have B : 0<1+|y| := by positivity
  unfold squeeze
  rw [div_lt_div_iff₀ A B]
  by_cases X : 0≤x
  · rw [abs_of_nonneg X,abs_of_nonneg (X.trans H.le)]
    nlinarith
  · by_cases Y : y≤0
    · rw [abs_of_nonpos (le_of_not_ge X),abs_of_nonpos Y]
      nlinarith
    · have L : x*(1+|y|)<0 := mul_neg_of_neg_of_pos (lt_of_not_ge X) B
      have R : 0<y*(1+|x|) := mul_pos (lt_of_not_ge Y) A
      exact L.trans R

def anchor (a : Fin n→ℚ) (i : Fin n) : ℚ := 3*(i.val:ℚ)+squeeze (a i)

theorem anchor_cross (a b : Fin n→ℚ) {i j : Fin n} (H : i<j) :
    anchor a i<anchor b j := by
  have I : (i.val:ℚ)+1≤j.val := by exact_mod_cast Nat.succ_le_of_lt H
  have A := (squeeze_bounds (a i)).2
  have B := (squeeze_bounds (b j)).1
  unfold anchor
  linarith

theorem anchor_strict (a : Fin n→ℚ) : StrictMono (anchor a) :=
  fun _ _ H=>anchor_cross a a H

theorem anchor_apart (a b : Fin n→ℚ) : apart (anchor a) (anchor b) := by
  intro i j H
  exact max_lt (lt_min (anchor_cross a a H) (anchor_cross a b H))
    (lt_min (anchor_cross b a H) (anchor_cross b b H))

theorem anchor_sign (a b : Fin n→ℚ) : signs a b (anchor a) (anchor b) := by
  intro i
  unfold anchor
  rw [add_lt_add_iff_left,add_lt_add_iff_left]
  exact ⟨squeeze_strict.lt_iff_lt.symm,squeeze_strict.lt_iff_lt.symm⟩

theorem anchor_inj : Function.Injective (anchor (n:=n)) := by
  intro a b E
  funext i
  have H := congrFun E i
  unfold anchor at H
  exact squeeze_strict.injective (add_left_cancel H)

/-- A comparison relation on increasing support tuples whose local
comparisons in disjoint coordinate windows are sign-invariant. -/
structure GlobalOrder (n : ℕ) where
  lt : (Fin n→ℚ)→(Fin n→ℚ)→Prop
  irrefl : ∀ a, StrictMono a→¬lt a a
  trans : ∀ {a b c}, StrictMono a→StrictMono b→StrictMono c→lt a b→lt b c→lt a c
  total : ∀ a b,StrictMono a→StrictMono b→a≠b→lt a b∨lt b a
  localSign : ∀ {a b c d}, apart a b→apart c d→signs a b c d→(lt a b↔lt c d)
  monotone : ∀ {a b}, StrictMono a→StrictMono b→(∀ i,a i≤b i)→(∃ i,a i<b i)→lt a b

namespace GlobalOrder
variable (G : GlobalOrder n)

def priority : SignOrder (Fin n) where
  lt a b := G.lt (anchor a) (anchor b)
  irrefl a := G.irrefl _ (anchor_strict a)
  trans H K := G.trans (anchor_strict _) (anchor_strict _) (anchor_strict _) H K
  total a b H := G.total _ _ (anchor_strict a) (anchor_strict b) (fun E=>H (anchor_inj E))
  sign {a b c d} H := G.localSign (anchor_apart a b) (anchor_apart c d)
    (fun i=>⟨((anchor_sign a b i).1.symm.trans (H i).1).trans (anchor_sign c d i).1,
      ((anchor_sign a b i).2.symm.trans (H i).2).trans (anchor_sign c d i).2⟩)
  monotone {a b} M H := by
    obtain ⟨i,L⟩ := H
    exact G.monotone (anchor_strict a) (anchor_strict b)
      (fun j=>by unfold anchor; exact (add_le_add_iff_left _).mpr (squeeze_strict.monotone (M j)))
      ⟨i,(anchor_sign a b i).1.mp L⟩

/-- The priority comparison actually extends across arbitrary
interleaving of the supports. Straight-line interpolation reduces
it to finitely many independent-window comparisons, all with the
same signs. -/
theorem global_priority_wins {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b)
    {i : Fin n} (I : a i<b i)
    (H : ∀ j∈SignOrder.losses a b,G.priority.beats i j) : G.lt a b := by
  have W : G.lt (anchor a) (anchor b) := G.priority.priority_wins I H
  obtain ⟨N,Npos,u,U0,UN,Steps⟩ := interpolation_chain A B
  have Strong (k : ℕ) (K : k≤N) : StrictMono (u k) := by
    by_cases E : k=N
    · rw [E,UN];exact B
    have L : k<N := lt_of_le_of_ne K E
    intro i j J
    exact (le_max_left (u k i) (u (k+1) i)).trans_lt
      (((Steps k L).1 i j J).trans_le (min_le_left ..))
  have Step (k : ℕ) (K : k<N) : G.lt (u k) (u (k+1)) :=
    (G.localSign (anchor_apart a b) (Steps k K).1 (fun j=>
      ⟨((anchor_sign a b j).1.symm.trans ((Steps k K).2 j).1),
        ((anchor_sign a b j).2.symm.trans ((Steps k K).2 j).2)⟩)).mp W
  have Chain : ∀ k, k<N→G.lt (u 0) (u (k+1)) := by
    intro k
    induction k with
    | zero => exact Step 0
    | succ k IH =>
      intro K
      exact G.trans (Strong 0 (by omega)) (Strong (k+1) (by omega)) (Strong (k+2) (by omega))
        (IH (by omega)) (Step (k+1) K)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt Npos)
  simpa only [U0,UN] using Chain m (by omega)

theorem global_priority_exact {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b)
    {i : Fin n} (N : a i≠b i) (H : ∀ j,a j≠b j→j≠i→G.priority.beats i j) :
    G.lt a b↔a i<b i := by
  constructor
  · intro R
    rcases lt_or_gt_of_ne N with L|L
    · exact L
    · have T := global_priority_wins G B A L (by
        intro j J
        have E := SignOrder.losses_mem.mp J
        exact H j E.ne (fun E'=>by subst j;exact L.not_gt E))
      exact (G.irrefl a A (G.trans A B A R T)).elim
  · intro L
    apply global_priority_wins G A B L
    intro j J
    have E := SignOrder.losses_mem.mp J
    exact H j E.ne' (fun E'=>by subst j;exact L.not_gt E)

#print axioms priority
#print axioms global_priority_wins
#print axioms global_priority_exact
end GlobalOrder
end LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal
