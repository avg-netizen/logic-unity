import LogicUnity.CrossRepo.PointerCoverCofinality

/-!
# Enlarging the normal base thins every positive section
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)

theorem thin_base (a : K) (v : Order.IsNormal F) (e : EpsilonRange F)
    (u : Order.IsNormal G) (k : EpsilonRange G) (h : F ≤ G) (b : K) (t : 0 < b) :
    Set.range (level a G b) ⊆ Set.range (level a F b) := by
  induction a using WellFoundedLT.induction generalizing F G b with
  | _ a lower =>
    induction b using WellFoundedLT.induction with
    | _ b earlier =>
      intro z hz
      apply (mem_range_sec a v (e.pos 0) t.ne').mpr
      intro i lt
      have r := sec_fix a u (k.pos 0) lt hz
      have sm : level a F i ≤ level a G i := by
        rcases (zero_le (a:=i)).eq_or_lt with l|l
        · subst i
          change Sec _ _ 0 ≤ Sec _ _ 0
          rwa [sec_zero_coef,sec_zero_coef]
        exact compare_ranges (level_normal v e _ _) (level_normal u k _ _) (earlier i lt l)
      refine ⟨le_antisymm ((sm z).trans_eq r.1) (level_normal v e _ _).strictMono.le_apply,?_⟩
      intro q l
      have pos : 0 < z := ((k.atLevel u a i).pos z).trans_eq r.1
      have sub := lower q l (level_normal v e a i) (e.atLevel v a i)
        (level_normal u k a i) (k.atLevel u a i) sm z pos
      have m := compare_ranges (level_normal (level_normal v e a i) (e.atLevel v a i) q z)
        (level_normal (level_normal u k a i) (k.atLevel u a i) q z) sub
      exact le_antisymm ((m 0).trans_eq (r.2 q l))
        (diag_normal q (level_normal v e a i) ((e.atLevel v a i).pos 0)).strictMono.le_apply

theorem section_base (v : Order.IsNormal F) (e : EpsilonRange F)
    (u : Order.IsNormal G) (k : EpsilonRange G) (h : F ≤ G) (a b : K) (t : 0 < b) :
    sectionAfter F a b ≤ sectionAfter G a b := by
  apply compare_ranges (section_normal v e _ _) (section_normal u k _ _)
  intro z r
  obtain ⟨l,j⟩ := (section_tail u k a b z).mp r
  exact (section_tail v e a b z).mpr ⟨l,thin_base a v e u k h b t j⟩

theorem Tri.base (v : Order.IsNormal F) (e : EpsilonRange F)
    (u : Order.IsNormal G) (k : EpsilonRange G) (h : F ≤ G) (p : Tri) :
    p.val F ≤ p.val G := by
  induction p with
  | atom => exact le_rfl
  | branch i _ _ _ l m n =>
    refine (act_le v e i l m n).trans ?_
    rw [val]
    unfold act
    split_ifs
    · exact le_rfl
    · exact le_rfl
    exact section_base v e u k h _ _ (zero_lt_one.trans_le (le_max_left ..)) _

#print axioms thin_base
#print axioms section_base
#print axioms Tri.base

end
end LogicUnity.CrossRepo.PointerCover.Stack
