import LogicUnity.CrossRepo.LineagesBaseCore

/-!
# Transport of finite forcing through open and closed blocks
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

def Chart (x d : Ord) : Prop :=
  ∀ {u v}, 0 < u → u ≤ v → v ≤ d →
    (Q 1 (x+u) (x+v) ↔ Q 1 u v) ∧ (Q 2 (x+u) (x+v) ↔ Q 2 u v)

def Band (x : Ord) : Prop :=
  ∀ {u v}, 0 < u → u ≤ v → v < coreBound →
    (Q 1 (x+u) (x+v) ↔ Q 1 u v) ∧ (Q 2 (x+u) (x+v) ↔ Q 2 u v)

theorem low_not_far (h : x < coreBound) : ¬ Far x :=
  fun H => coreBound_min1_of hQ _ h (H _ h.le)

theorem far_shift (W : ShiftWall Q x) (p : 0 < u) (U : Far u) : Far (x+u) := by
  intro y l
  have e := Ordinal.add_sub_cancel_of_le ((le_self_add : x ≤ x+u).trans l)
  have v : u ≤ y-x := (add_le_add_iff_left x).mp (by rwa [e])
  have B := (W.shift hQ p v).1.mpr (U _ v)
  rwa [e] at B

theorem zero_one {k : ℕ} (a : 1 ≤ k) (b : k ≤ 2) (H : Q k 0 x) : x = 0 :=
  by_contra fun e => (hardWall_zero hQ).not_rows hQ a b le_rfl (lt_of_le_of_ne zero_le
    (Ne.symm e)) H

/-- Translate a test from [0,d]. The extra condition matters only for points of
unbounded reach in the test. Small open blocks contain none. -/
theorem Pin.translate (P : Pin t x) (v : x+d ≤ t) (U : Pin d u) (S : Chart x d)
    (A : ∀ z ≤ d, 0 < z → Far z → Far (x+z)) : Pin t (x+u) := by
  obtain ⟨F,i,B,E⟩ := P
  obtain ⟨G,j,C,H⟩ := U
  let V := F ∪ G.image (x+·)
  have I : F ⊆ V := Finset.subset_union_left
  have J (z : Ord) (h : z ∈ G) : x+z ∈ V :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  refine ⟨V,J _ j,?_,?_⟩
  · intro y a
    rcases Finset.mem_union.mp a with p|p
    · exact B _ p
    obtain ⟨z,r,rfl⟩ := Finset.mem_image.mp p
    exact ((add_le_add_iff_left x).mpr (C _ r)).trans v
  intro g T
  have e := E g (T.sub I)
  let f := fun z => g (x+z) - x
  have Y (z : Ord) (h : z ∈ G) : x+f z = g (x+z) := by
    apply Ordinal.add_sub_cancel_of_le
    rcases (zero_le : 0 ≤ z).eq_or_lt with rfl|p
    · simp [e]
    have L := T.mono x (I i) _ (J _ h) (by simpa using (add_lt_add_iff_left x).mpr p)
    rw [e] at L
    exact L.le
  have D (z : Ord) (h : z ∈ G) : f z ≤ z :=
    (add_le_add_iff_left x).mp ((Y _ h).trans_le (T.down _ (J _ h)))
  have M (y : Ord) (p : y ∈ G) (z : Ord) (q : z ∈ G) (l : y < z) : f y < f z := by
    rw [← add_lt_add_iff_left x,Y _ p,Y _ q]
    exact T.mono _ (J _ p) _ (J _ q) ((add_lt_add_iff_left x).mpr l)
  have pos (y : Ord) (p : y ∈ G) (r : 0 < y) : 0 < f y := by
    rw [← add_lt_add_iff_left x,add_zero,Y _ p]
    have L := T.mono x (I i) _ (J _ p) (by simpa using (add_lt_add_iff_left x).mpr r)
    rwa [e] at L
  have Z (y : Ord) (p : y ∈ G) (z : Ord) (q : z ∈ G) (l : y < z) (r : 0 < y) :
      (Q 1 y z → Q 1 (f y) (f z)) ∧ (Q 2 y z → Q 2 (f y) (f z)) := by
    have t := S r l.le (C _ q)
    have m := S (pos _ p r) (M _ p _ q l).le ((D _ q).trans (C _ q))
    rw [Y _ p,Y _ q] at m
    exact ⟨fun s => m.1.mp (T.one _ (J _ p) _ (J _ q) (t.1.mpr s)),
      fun s => m.2.mp (T.two _ (J _ p) _ (J _ q) (t.2.mpr s))⟩
  have R : Trial d G f := by
    refine ⟨D,M,?_,?_,?_⟩
    · intro y p z q r
      rcases (rows_le hQ (by decide : 1 ≤ 2) r).eq_or_lt with rfl|l
      · exact rows_refl hQ (by decide) (by decide) _
      rcases (zero_le : 0 ≤ y).eq_or_lt with a|a
      · subst y
        exact (l.ne' (zero_one le_rfl (by decide) r)).elim
      exact (Z _ p _ q l a).1 r
    · intro y p z q r
      rcases (rows_le hQ le_rfl r).eq_or_lt with rfl|l
      · exact rows_refl hQ (by decide) (by decide) _
      rcases (zero_le : 0 ≤ y).eq_or_lt with a|a
      · subst y
        exact (l.ne' (zero_one (by decide) le_rfl r)).elim
      exact (Z _ p _ q l a).2 r
    · intro y p r
      rcases (zero_le : 0 ≤ y).eq_or_lt with a|a
      · subst y
        exact (low_not_far coreBound_pos r).elim
      apply (S (pos _ p a) ((D _ p).trans (C _ p)) le_rfl).1.mp
      rw [Y _ p]
      exact rows1_between hQ ((T.down _ (J _ p)).trans
        ((add_le_add_iff_left x).mpr (C _ p))) v (T.far _ (J _ p) (A _ (C _ p) a r))
  exact (Y _ j).symm.trans (congrArg (x+·) (H f R))

#print axioms Pin.translate

end
end LogicUnity.CrossRepo.Lineages
