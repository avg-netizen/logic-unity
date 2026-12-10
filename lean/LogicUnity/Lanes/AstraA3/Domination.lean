import LogicUnity.Lanes.AstraA3.Scale

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators

namespace Domination

/-- A comparison can use a floor on the *larger* argument, even if the smaller
argument lies below that floor. -/
def Rel (b : O) (g h : Op) := ∀ ⦃x y⦄, x ≤ y → b ≤ y → g x ≤ h y

theorem Rel.floor {b c : O} {g h : Op} (r : Rel b g h) (bc : b ≤ c) : Rel c g h :=
  fun _ _ hxy hc => r hxy (bc.trans hc)

theorem rel_hier {b : O} {g h : Op} (r : Rel b g h) (he : Exp h) :
    ∀ a, Rel b (Hier g a) (Hier h a) := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => rwa [Hier_zero,Hier_zero]
  | add_one a ih =>
    intro x y hxy hby
    rw [Hier_add_one,Hier_add_one]
    apply Ordinal.iSup_le
    intro n
    have loop (n : ℕ) : (Hier g a)^[n] x ≤ (Hier h a)^[n] y ∧ b ≤ (Hier h a)^[n] y := by
      induction n with
      | zero => exact ⟨hxy,hby⟩
      | succ n hn =>
        simp only [Function.iterate_succ_apply']
        exact ⟨ih hn.1 hn.2,hn.2.trans (lt_Hier he a _).le⟩
    exact (loop n).1.trans (Ordinal.le_iSup (fun n : ℕ => (Hier h a)^[n] y) n)
  | limit a ha ih =>
    intro x y hxy hby
    rw [Hier_limit _ ha,Hier_limit _ ha]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 hxy hby).trans
      (Ordinal.le_iSup (fun j : Set.Iio a => Hier h j.1 y) j)

/-- Uniform comparison of transformers above every larger floor. -/
def Over (b : O) (T U : Transformer) :=
  ∀ {c g h}, b ≤ c → Rel c g h → Exp h → Rel c (T g) (U h)

theorem rel_it {T U : Transformer} {b c : O} {g h : Op} (ht : Over b T U)
    (hu : Raises U) (bc : b ≤ c) (r : Rel c g h) (he : Exp h) (a : O) :
    Rel c (it T a g) (it U a h) := by
  induction a using Ordinal.limitRecOn with
  | zero => rwa [iter_zero,iter_zero]
  | add_one a ih => rw [iter_succ,iter_succ]; exact ht bc ih (it_exp hu he a)
  | limit a ha ih =>
    intro x y hxy hcy
    rw [iter_limit _ _ ha,iter_limit _ _ ha]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 hxy hcy).trans
      (Ordinal.le_iSup (fun j : Set.Iio a => it U j.1 h y) j)

theorem B_over (d : ℕ) : Over 0 (B d) (B d) := by
  induction d with
  | zero =>
    intro c g h _ r he x y hxy hcy
    exact ((rel_hier r he (ω^x)) hxy hcy).trans
      (Hier_idx_mono he y (opow_le_opow_right omega0_pos hxy))
  | succ d ih =>
    intro c g h hc r he x y hxy hcy
    exact ((rel_it ih (raises_B d) hc r he (ω^ω^x)) hxy hcy).trans
      ((it_strict (raises_B d) he y).monotone (opow_le_opow_right omega0_pos
        (opow_le_opow_right omega0_pos hxy)))

noncomputable def G (n : ℕ) := B n (action 0)
noncomputable def K (n : ℕ) := G n 0

theorem base_rel (b : O) : Rel b (action 0) (action 0) :=
  fun _ _ h _ => add_le_add h (opow_le_opow_right omega0_pos h)

theorem G_mono (d : ℕ) : Monotone (G d) := fun _ _ h =>
  (B_over d zero_le (base_rel 0) (calibrates 0).expansive) h zero_le

theorem G_exp (d : ℕ) : Exp (G d) :=
  fun s => ((calibrates 0).expansive s).trans (raises_B d _ (calibrates 0).expansive s)

theorem G_level {d n : ℕ} (h : d ≤ n) (s : O) : G d s ≤ G n s :=
  (strict_B (calibrates 0).expansive s).monotone h

theorem second_le (n : ℕ) (s : O) : B n (G n) s ≤ G (n+1) s := by
  have hw : (2 : O) ≤ ω^ω^s := by
    apply (show (2 : O) ≤ ω by exact_mod_cast (natCast_lt_omega0 2).le).trans
    nth_rw 1 [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
  have H := (it_strict (raises_B n) (calibrates 0).expansive s).monotone hw
  change it (B n) 2 (action 0) s ≤ _ at H
  rwa [show (2 : O) = (0+1)+1 by norm_num,iter_succ,iter_succ,iter_zero] at H

/-- At zero the next level dominates applying the current operator to its own
value at zero. -/
theorem G_K (n : ℕ) : G n (K n) ≤ K (n+1) := by
  have two : G n (K n) ≤ B 0 (G n) 0 := by
    change _ ≤ Hier (G n) (ω^(0 : O)) 0
    rw [opow_zero,Hier_one]
    exact Ordinal.le_iSup (fun j : ℕ => (G n)^[j] 0) 2
  exact two.trans (((strict_B (G_exp n) 0).monotone (Nat.zero_le n)).trans (second_le n 0))

/-- An intrinsic bound with a finite witness. -/
def Small (x : O) := ∃ n, x ≤ K n

theorem Small.down {x y : O} (h : Small y) (e : x ≤ y) : Small x := by
  obtain ⟨n,hn⟩ := h; exact ⟨n,e.trans hn⟩

theorem sm_zero : Small 0 := ⟨0,zero_le⟩
theorem sm_one : Small 1 := ⟨0,Order.one_le_iff_pos.2 (G_exp 0 0)⟩

theorem Small.max {x y : O} (h : Small x) (k : Small y) : Small (max x y) := by
  obtain ⟨n,hn⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨Nat.max n j,max_le (hn.trans (G_level (le_max_left ..) _)) (hj.trans (G_level (le_max_right ..) _))⟩

theorem Small.apply_G {s : O} (h : Small s) (d : ℕ) : Small (G d s) := by
  obtain ⟨n,hn⟩ := h
  let k := Nat.max n d
  have hnk : n ≤ k := le_max_left ..
  have hdk : d ≤ k := le_max_right ..
  exact ⟨k+1,(G_level hdk s).trans ((G_mono k (hn.trans (G_level hnk 0))).trans (G_K k))⟩

theorem Small.base {s : O} (h : Small s) : Small (action 0 s) :=
  (h.apply_G 0).down (raises_B 0 _ (calibrates 0).expansive s).le

theorem Small.pow {s : O} (h : Small s) : Small (ω^s) := h.base.down le_add_self

theorem Small.add {s t : O} (hs : Small s) (ht : Small t) : Small (s+t) :=
  (hs.max ht).base.down (add_le_add (le_max_left ..) ((le_max_right ..).trans (right_le_opow _ one_lt_omega0)))

theorem small_iff (s : O) : Small s ↔ s < candidate := by
  constructor
  · rintro ⟨n,hn⟩
    have inc := strict_B (calibrates 0).expansive 0 (Nat.lt_succ_self n)
    exact (hn.trans_lt inc).trans_le (((right_le_opow _ one_lt_omega0).trans
      (right_le_opow _ one_lt_omega0)).trans (Ordinal.le_iSup predicted (n+1)))
  · intro hs
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hs
    exact (show Small (K n) from ⟨n,le_rfl⟩).pow.pow.down hn.le

end Domination
end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.Domination.B_over
#print axioms LogicUnity.Lanes.AstraA3.Domination.small_iff
