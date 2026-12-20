import LogicUnity.CrossRepo.ConeWilkenCompareSums

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}
variable {p q : Letter} {xs ys : List Letter}

/-! The two alternatives behind strictness of the Wilken comparison.

If the inner source increases, every earlier rank i parameter of the
left side is small enough on the right. Otherwise a visible parameter on
the right already dominates the whole left letter. -/

theorem same_level_lt (hi : i < N) (vx : Word F N n xs) (vy : Word F N m ys)
    (p : LetterOK F N (n+1) (collapse F N i xs)) (q : LetterOK F N (m+1) (collapse F N i ys))
    (ih : ∀ {r s : ℕ}, r+s < n+1+(m+1) →
      ∀ p q, LetterOK F N r p → LetterOK F N s q → p.src < q.src → p.dst < q.dst)
    (e : theta F.Ω N i (source xs) < theta F.Ω N i (source ys)) :
    psiN N i (code i xs) < psiN N i (code i ys) := by
  have u := vx.collapses hi
  have v := vy.collapses hi
  rcases lt_trichotomy (source xs) (source ys) with l|l|l
  · have parm := mem_param_hull hi F.ladder le_rfl v.le (theta_spec hi v).2.1
      ((theta_lt_theta_iff hi l u v).mp e)
    have low := vx.small v.le (code_pos i ys)
      (fun t ht => ih (by omega) t _ ht q) parm
    have body := vx.compare_of_letters vy (ih (by omega)) l
    exact vx.strict (suffix_lt low body)
  · exact (e.ne (congrArg _ l)).elim
  · have miss : ¬ Param F N i (theta F.Ω N i (source xs)) (source ys) :=
      fun z => lt_asymm e (theta_lt_theta hi l u (z.mono zero_le le_rfl) v)
    obtain ⟨t, ht, bt, qt⟩ := vy.obstruction (Omega_le_theta hi F.ladder) miss (lt_code i ys)
    have le : (collapse F N i xs).dst ≤ t.dst := by
      rcases bt.lt_or_eq with b|b
      · exact (ih (by omega) _ _ p ht b).le
      · exact (congrArg Letter.dst (p.unique ht b)).le
    exact le.trans_lt qt

theorem LetterOK.strict (vp : LetterOK F N n p) (vq : LetterOK F N m q) (e : p.src < q.src) :
    p.dst < q.dst := by
  induction total : n+m using Nat.strong_induction_on generalizing n m p q with
  | h r ih =>
    cases n with
    | zero => exact False.elim vp
    | succ n =>
      cases m with
      | zero => exact False.elim vq
      | succ m =>
        obtain ⟨j, xs, hj, vx, _, rfl⟩ := vp.unfold
        obtain ⟨k, ys, hk, vy, _, rfl⟩ := vq.unfold
        rcases lt_trichotomy j k with jk|rfl|kj
        · exact ((psiN_spec ..).2.1.trans_le (baseN_mono jk)).trans (psiN_spec ..).1
        · subst r
          exact same_level_lt hj vx vy vp vq
            (fun {a b} l _ _ u v g => ih (a+b) l u v g rfl) e
        · exact (lt_asymm e (separate kj hj (vy.collapses hk))).elim

theorem Word.compare (vx : Word F N n xs) (vy : Word F N m ys) (e : source xs < source ys) :
    target xs < target ys :=
  vx.compare_of_letters vy (fun _ _ => LetterOK.strict) e

end LogicUnity.CrossRepo.ConeWilkenCompare

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.same_level_lt
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.LetterOK.strict
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.compare

